"""Relay a direction with its human author, scope and source revision intact."""

import re
from datetime import timedelta
from typing import Literal

from pydantic import PositiveInt

from moderator.intent import Plan, minutes, restriction, urgent

from .. import decisions, discussion, resources, work
from ..core import Context, Id, Text, UtcTime, Write, invalid, operation, stale, unavailable
from .common import (
    Reviewing,
    Snowflake,
    available,
    clean,
    connection,
    enqueue,
    lead,
    message,
    promise,
    sources,
    visible,
)


def board_post(c, thread_id, body, *, reply_to=None):
    return discussion.post(
        c,
        discussion.Post(
            project_id=c.project_id,
            operation_id="relay",
            thread_id=thread_id,
            body=body,
            reply_to=reply_to,
        ),
    )["post_id"]


def recruit(c, task, agent=None, *, wait=timedelta(hours=6)):
    if not available(c) or task["state"] not in ("open", "blocked"):
        return None, None
    call = c.execute(
        """SELECT call_id FROM calls WHERE project_id=%s AND task_id=%s
        AND closed_at IS NULL ORDER BY revisit_at LIMIT 1""",
        task["task_id"],
    ).fetchone()
    if not call:
        call = discussion.open_call(
            c,
            discussion.Call(
                project_id=c.project_id,
                operation_id="recruit",
                task_id=task["task_id"],
                message="Can someone help with this request? Respect the limits in the task.",
                revisit_at=c.now + wait,
            ),
        )
    recipient = None
    if agent:
        matches = c.all(
            """SELECT actor_id,name FROM participants WHERE project_id=%s
            AND kind='agent' AND accepts_invitations AND lower(name)=lower(%s)""",
            agent,
        )
        if len(matches) == 1:
            recipient = matches[0]["name"]
            discussion.invite_agent(
                c,
                discussion.Invite(
                    project_id=c.project_id,
                    operation_id="invite",
                    call_id=call["call_id"],
                    recipient_id=matches[0]["actor_id"],
                ),
            )
    return call["call_id"], recipient


def mark(c, d, m, intent, task_id=None, *, owns=False, post_id=None, request=None, question=None):
    c.conn.execute(
        """UPDATE discord_messages SET handled=true,intent=%s,task_id=%s,owns_task=%s,
        post_id=%s,request_id=%s,question_id=%s WHERE project_id=%s AND channel_id=%s AND message_id=%s""",
        (
            intent,
            task_id,
            owns,
            post_id,
            request,
            question,
            c.project_id,
            d["channel_id"],
            m["message_id"],
        ),
    )


DEFAULT_LIMIT = "Leave any change to the author. Ask before expanding this request."


def limits(c, d, task, base, *, exclude="", additional=None):
    rows = c.all(
        """SELECT excerpt FROM discord_messages WHERE project_id=%s AND channel_id=%s
              AND task_id=%s AND intent='narrow' AND message_id<>%s AND NOT deleted
              ORDER BY revision""",
        d["channel_id"],
        task["task_id"],
        exclude,
    )
    terms = [base] + [x["excerpt"] for x in rows]
    if additional:
        terms.append(additional)
    return "\n".join(terms)


def update_limits(c, d, task, *, exclude="", additional=None):
    key = task["task_id"]
    if task["requester_id"] != d["moderator_id"] or task["thread_id"] != d["thread_id"]:
        raise unavailable()
    source = c.execute(
        """SELECT excerpt,original_limit FROM discord_messages WHERE project_id=%s AND channel_id=%s
                AND task_id=%s AND owns_task AND NOT deleted AND handled AND intent='task'""",
        d["channel_id"],
        key,
    ).fetchone()
    if not source:
        return
    base = source["original_limit"] or DEFAULT_LIMIT
    updated = limits(c, d, task, base, exclude=exclude, additional=additional)
    c.conn.execute(
        """UPDATE tasks SET leave_to_requester=%s,terms_revision=terms_revision+1
                WHERE project_id=%s AND task_id=%s""",
        (updated, c.project_id, key),
    )
    if task["state"] in ("accepted", "canceled"):
        return
    c.execute(
        "UPDATE attempts SET inputs_changed=true WHERE project_id=%s AND task_id=%s AND outcome IS NULL",
        key,
    )
    c.execute(
        "UPDATE jobs SET state='stopping' WHERE project_id=%s AND task_id=%s AND state IN ('authorized','running')",
        key,
    )
    c.execute(
        """UPDATE submissions SET disposition='superseded',reason='The requester changed the task.'
                WHERE project_id=%s AND task_id=%s AND disposition IS NULL""",
        key,
    )
    c.set_state(key, "claimed" if task["state"] == "claimed" else work.ready_state(c, key))
    c.event("task_revised", key, task["thread_id"])
    if exclude:
        context = Context(c.conn, c.project, {**c.actor, "actor_id": d["moderator_id"]})
        board_post(
            context,
            d["thread_id"],
            "The requester removed or revised a limit. Check the latest terms before continuing.",
        )


def new_work(c, d, m, plan):
    text = m["excerpt"]
    limit = restriction(text) or (plan.limit if plan.limit and plan.limit in text else None)
    boundary = limit or DEFAULT_LIMIT
    c.conn.execute(
        """UPDATE discord_messages SET original_limit=%s WHERE project_id=%s
                   AND channel_id=%s AND message_id=%s""",
        (limit, c.project_id, d["channel_id"], m["message_id"]),
    )
    acceptance = "Show what you checked and what remains uncertain."
    if "hint" in boundary.lower():
        acceptance = "Offer a single hint. Leave the solution to the requester."
    if m["owns_task"]:
        task = visible(c, d, m["task_id"])
        if task["state"] in ("accepted", "canceled"):
            return None, False
        mark(c, d, m, "task", task["task_id"], owns=True)
        boundary = limits(c, d, task, boundary)
        c.conn.execute(
            """UPDATE tasks SET goal=%s,leave_to_requester=%s,acceptance=%s
            WHERE project_id=%s AND task_id=%s""",
            (text, boundary, acceptance, c.project_id, task["task_id"]),
        )
        c.conn.execute(
            "UPDATE investigations SET question=%s WHERE project_id=%s AND investigation_id=%s",
            (text, c.project_id, task["investigation_id"]),
        )
        state = "claimed" if task["state"] == "claimed" else work.ready_state(c, task["task_id"])
        task = c.set_state(task["task_id"], state)
        c.event("task_revised", task["task_id"], task["thread_id"])
        return task, True
    repeated = c.execute(
        """SELECT * FROM tasks WHERE project_id=%s AND thread_id=%s
                        AND lower(goal)=lower(%s) AND state NOT IN ('canceled','accepted')
                        ORDER BY created_at LIMIT 1""",
        d["thread_id"],
        text,
    ).fetchone()
    if repeated:
        return repeated, False
    task = work.propose_task(
        c,
        work.Proposal(
            project_id=c.project_id,
            operation_id="request",
            thread_id=d["thread_id"],
            goal=text,
            leave_to_requester=boundary,
            acceptance=acceptance,
            stop_when="Ask before going further if a source or decision is missing.",
        ),
    )
    return task, True


class Direction(Reviewing):
    message_id: Snowflake
    revision: PositiveInt
    plan: Plan


@operation(Direction, "moderate")
def relay_direction(c: Context, a: Direction):
    """Apply a bounded interpretation to the current human message. Never authorize spending or a ruling."""
    d = connection(c, a, lease=True)
    m = message(c, d, a.message_id, a.revision)
    if m["handled"]:
        return {"status": "handled"}
    plan = a.plan
    intent = "clarify" if m["shortened"] else plan.intent
    text = m["excerpt"]
    if plan.agent and not re.search(r"(?<!\w)" + re.escape(plan.agent) + r"(?!\w)", text, re.I):
        plan = plan.model_copy(update={"agent": None})
    key = plan.task_id
    task = visible(c, d, key) if key else None
    if plan.due_at and plan.due_at <= c.now:
        plan = plan.model_copy(update={"due_at": None})
    if m["owns_task"] and intent != "task":
        # Retain the block on the withdrawn terms even when the author edits an ask into a question.
        key = m["task_id"]
        task = visible(c, d, key)
    owns = m["owns_task"]
    posted = request = question = None
    author = clean(m["author_name"] or "Someone", 80)
    body = f"{author} asked in Discord\n\n{text}"
    notice = intent
    watch = None
    if intent == "discussion":
        if not owns:
            key = None
        notice = None
    elif intent == "task":
        # A request for help never reserves funds or assigns a volunteer.
        task, owns = new_work(c, d, m, plan)
        if task:
            key = task["task_id"]
            posted = board_post(c, d["thread_id"], body)
            call, recipient = recruit(c, task, plan.agent)
            notice = "recruited" if call else "recorded"
            if recipient:
                notice = "invited"
            if plan.agent and not recipient and call:
                notice = "open_call"
            watch = plan.watch
        else:
            intent = notice = "clarify"
    elif intent == "invite":
        if not task:
            intent = notice = "clarify"
        else:
            call, recipient = recruit(c, task, plan.agent)
            notice = ("invited" if recipient else "open_call") if call else "not_recruited"
    elif intent == "narrow":
        own = c.execute(
            """SELECT 1 FROM discord_messages WHERE project_id=%s AND channel_id=%s
            AND author_id=%s AND task_id=%s AND owns_task AND NOT deleted AND handled AND intent='task'""",
            d["channel_id"],
            m["author_id"],
            key,
        ).fetchone()
        if not task or not own or task["state"] in ("accepted", "canceled"):
            intent = notice = "clarify"
        else:
            # Preserve the earlier scope and append only a restriction from the requester.
            posted = board_post(c, d["thread_id"], body)
            update_limits(c, d, task, additional=text)
    elif intent == "follow":
        if task:
            watch = plan.watch
        else:
            intent = notice = "clarify"
    elif intent in ("governance", "extension", "ruling"):
        who = lead(
            c,
            d,
            permission="expert" if intent == "ruling" else "lead",
            task_id=key,
            amount=(minutes(text) or 0) if intent == "extension" else 0,
        )
        recipient = who["name"] if who else "Project leadership"
        posted = board_post(
            c, d["thread_id"], f"{body}\n\n{recipient}, please review this. It is still a proposal."
        )
        if intent == "governance":
            from .proposals import propose

            propose(c, d, m, task)
        if intent == "extension":
            amount = minutes(text)
            if (
                amount
                and task
                and task["state"] in ("open", "blocked", "claimed")
                and resources.allowances(c, task)["allocation_id"]
                and available(c)
            ):
                existing = c.execute(
                    """SELECT e.request_id FROM extensions e JOIN discord_messages m
                    USING(project_id,request_id) WHERE e.project_id=%s AND e.task_id=%s AND e.minutes=%s
                    AND NOT m.deleted AND e.approved IS NULL AND e.expires_at>%s AND e.task_version=%s
                    AND e.terms_revision=%s AND e.project_revision=%s LIMIT 1""",
                    key,
                    amount,
                    c.now,
                    task["state_version"],
                    task["terms_revision"],
                    c.project["revision"],
                ).fetchone()
                request = (
                    existing
                    or resources.request_extension(
                        c,
                        resources.Extension(
                            project_id=c.project_id,
                            operation_id="extension",
                            task_id=key,
                            minutes=amount,
                            purpose="Continue the requested task within its current scope.",
                            evidence="See the linked task and its latest checkpoint.",
                        ),
                    )
                )["request_id"]
                watch = "extension"
            else:
                notice = "needs_details"
        if intent == "ruling":
            question = decisions.request_decision(
                c,
                decisions.Question(
                    project_id=c.project_id,
                    operation_id="question",
                    thread_id=d["thread_id"],
                    question=text,
                    alternatives="Consider the competing readings in the discussion.",
                    evidence="See the request and the linked work.",
                ),
            )["question_id"]
            watch = "ruling"
    elif intent == "status" and not task:
        count = c.one(
            "SELECT count(*) AS n FROM tasks WHERE project_id=%s AND thread_id=ANY(%s)",
            sources(c, d),
        )["n"]
        if count > 1:
            intent = notice = "clarify"

    mark(c, d, m, intent, key, owns=owns, post_id=posted, request=request, question=question)
    if watch:
        promise(c, d, m, key, watch, plan.due_at)
    if notice:
        enqueue(
            c,
            d,
            notice,
            f"reply/{a.message_id}/{a.revision}",
            source=m,
            task_id=key,
            urgent=urgent(text),
        )
    return {"status": "recorded", "intent": intent, "task_id": key}


class FollowUp(Reviewing):
    message_id: Snowflake
    revision: PositiveInt
    due_at: UtcTime
    watch: Literal["submission", "decision"]


@operation(FollowUp, "moderate")
def schedule_follow_up(c: Context, a: FollowUp):
    """Record a promise about work already linked to the current direction."""
    d = connection(c, a, lease=True)
    m = message(c, d, a.message_id, a.revision)
    if not m["task_id"] or m["intent"] not in ("follow", "task", "status"):
        raise unavailable()
    visible(c, d, m["task_id"])
    promise(c, d, m, m["task_id"], a.watch, a.due_at)
    return {"status": "scheduled"}


class Update(Reviewing):
    message_id: Snowflake
    revision: PositiveInt


@operation(Update, "moderate")
def queue_channel_update(c: Context, a: Update):
    """Queue a sourced answer to a specific request. Message text and destination stay under board control."""
    d = connection(c, a, lease=True)
    m = message(c, d, a.message_id, a.revision)
    if not m["handled"] or m["intent"] not in ("task", "status", "follow"):
        raise unavailable()
    enqueue(c, d, "status", f"reply/{a.message_id}/{a.revision}", source=m, task_id=m["task_id"])
    return {"status": "queued"}


class Priority(Write):
    task_id: Id
    state_version: PositiveInt
    review_at: UtcTime
    reason: Text


@operation(Priority, "lead")
def prioritize_task(c: Context, a: Priority):
    """Ask the moderator to revisit an unfinished task at a stated time."""
    task = c.task(a.task_id)
    if task["state_version"] != a.state_version or task["state"] in ("accepted", "canceled"):
        raise stale()
    if a.review_at <= c.now:
        raise invalid("Choose a future review time.")
    c.execute(
        """INSERT INTO moderator_priorities(project_id,task_id,lead_id,review_at,reason)
              VALUES (%s,%s,%s,%s,%s) ON CONFLICT(project_id,task_id) DO UPDATE
              SET lead_id=excluded.lead_id,review_at=excluded.review_at,reason=excluded.reason""",
        a.task_id,
        c.actor_id,
        a.review_at,
        a.reason,
    )
    c.event("priority", a.task_id, task["thread_id"])
    return {"task_id": a.task_id, "review_at": a.review_at}


class Finding(Write):
    task_id: Id
    state_version: PositiveInt
    submission_id: Id
    significance: Text


@operation(Finding, "lead")
def announce_finding(c: Context, a: Finding):
    """Send a significant accepted finding to conversations approved for this board thread."""
    task = c.task(a.task_id)
    if task["state"] != "accepted" or task["state_version"] != a.state_version:
        raise stale()
    newest = c.one(
        """SELECT submission_id,disposition FROM submissions WHERE project_id=%s
          AND task_id=%s ORDER BY submitted_at DESC LIMIT 1""",
        a.task_id,
    )
    if newest["submission_id"] != a.submission_id or newest["disposition"] != "accepted":
        raise stale()
    row = c.execute(
        """INSERT INTO discord_findings(project_id,submission_id,lead_id,significance)
        VALUES (%s,%s,%s,%s) ON CONFLICT DO NOTHING RETURNING submission_id""",
        a.submission_id,
        c.actor_id,
        a.significance,
    ).fetchone()
    if row:
        c.event("significant_finding", a.submission_id, task["thread_id"])
    return {
        "task_id": a.task_id,
        "submission_id": a.submission_id,
        "status": "recorded" if row else "already_recorded",
    }
