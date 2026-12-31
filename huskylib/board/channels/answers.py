"""Write short replies from current evidence. Never treat a model's prose as a result."""

import re
from datetime import datetime
from urllib.parse import urlsplit
from zoneinfo import ZoneInfo

from .common import available, clean, lead, sources
from .memory import facts, posts


def link(value):
    for candidate in re.findall(r"https?://[^\s<>]+", value or ""):
        try:
            url = urlsplit(candidate)
            if url.hostname and not url.username and not url.password and len(candidate) < 260:
                return f" [Source](<{candidate}>)"
        except ValueError:
            continue
    return ""


def time_at(d, value):
    if isinstance(value, str):
        value = datetime.fromisoformat(value)
    return value.astimezone(ZoneInfo(d["zone"])).strftime("%b %d at %H:%M %Z")


def message_link(d, mid):
    return f"https://discord.com/channels/{d['guild_id']}/{d['channel_id']}/{mid}"


def clue(text):
    # Only a worker's explicitly designated hint can go into a hint-only conversation.
    match = re.match(r"(?is)^\s*(?:hint|clue)\s*[:—-]\s*(.+?)(?:[.!?](?:\s|$)|\n|$)", text)
    if match and len(match[1]) <= 240:
        return " The worker suggests “" + clean(match[1], 240) + "”"
    return " I kept the full answer off Discord because you asked for a hint."


def task_status(c, d, task, source=None):
    key = task["task_id"]
    data = facts(c, d, key)
    paragraphs = []
    earlier = c.execute(
        """SELECT message_id,excerpt,author_name FROM discord_messages
            WHERE project_id=%s AND channel_id=%s AND task_id=%s AND NOT deleted
              AND handled AND intent='task' ORDER BY revision LIMIT 1""",
        d["channel_id"],
        key,
    ).fetchone()
    if earlier and (not source or earlier["message_id"] != source["message_id"]):
        author = clean(earlier["author_name"] or "A contributor", 70)
        paragraphs.append(
            f"[{author} asked](<{message_link(d, earlier['message_id'])}>) “{clean(earlier['excerpt'], 220)}”"
        )
    else:
        paragraphs.append(f"**{clean(task['goal'], 180)}**")
    claim = data["claim"]
    submission = data["submission"]
    limited = bool(re.search(r"(?i)\b(hint|first step|spoiler|clue)\b", task["leave_to_requester"]))
    if submission:
        who = clean(submission["name"], 60)
        if task["state"] == "accepted":
            finding = (
                clue(submission["answer"])
                if limited
                else clean(submission["answer"], 430) + link(submission["location"])
            )
            judge = clean(submission["judge"], 60)
            paragraphs.append(f"{judge} accepted {who}’s answer. {finding}")
            if not limited and submission["reason"]:
                paragraphs.append(clean(submission["reason"], 210))
        elif task["state"] == "in_review":
            line = f"{who} submitted an answer. It still needs a human decision."
            if limited:
                line += clue(submission["answer"])
            else:
                line += " " + clean(submission["answer"], 350) + link(submission["location"])
            paragraphs.append(line)
            if any(r["verdict"] in ("object", "request_changes") for r in submission["reviews"]):
                paragraphs.append("A reviewer asked for changes. The objection is still open.")
        elif task["state"] == "open":
            paragraphs.append(
                "The reviewer returned the submission. " + clean(submission["reason"], 200)
            )
    elif task["state"] == "canceled":
        paragraphs.append("The project lead canceled this task.")
    else:
        notes = [x for x in data["checkpoints"] if not x["inputs_changed"]]
        if not limited:
            for note in reversed(notes[:2]):
                paragraphs.append(
                    f"{clean(note['name'], 60)} reported “{clean(note['observation'], 220)}”"
                    + link(note["location"])
                )
        if claim:
            person = clean(claim["name"], 60)
            if claim["inputs_changed"]:
                paragraphs.append(
                    f"The inputs changed. {person} needs to check them before continuing."
                )
            else:
                line = f"{person} is working on it."
                if notes and notes[0]["name"] == claim["name"] and notes[0]["next_update_at"]:
                    line += f" The next update was promised for {time_at(d, notes[0]['next_update_at'])}."
                paragraphs.append(line)
        elif task["state"] == "blocked":
            paragraphs.append("Work is waiting on a prerequisite or revised instructions.")
        else:
            paragraphs.append("Nobody currently holds this task.")
        if not notes or limited:
            paragraphs.append("I have no checked finding to share yet.")
        else:
            paragraphs.append("This is preliminary. " + clean(notes[0]["limitations"], 180))
    if not limited:
        other = next((p for p in posts(c, d) if p["thread_id"] == task["thread_id"]), None)
        if other:
            paragraphs.append(
                f"On the board, {clean(other['name'], 60)} wrote “{clean(other['body'], 210)}”"
            )
    for q in data["decisions"][:2]:
        paragraphs.append(
            "The expert decided “" + clean(q["answer"], 170) + "”."
            if q["revision"]
            else "An expert still needs to decide “" + clean(q["question"], 170) + "”."
        )
    if any(j["state"] == "stopping" for j in data["jobs"]):
        paragraphs.append("The host has yet to confirm the stop.")
    if not available(c):
        paragraphs.insert(0, "New work is paused.")
    return "\n\n".join(paragraphs)


def conversation(c, d, source):
    if not source:
        return None
    prior = c.all(
        """SELECT message_id,author_name,excerpt,intent FROM discord_messages
        WHERE project_id=%s AND channel_id=%s AND NOT deleted AND handled AND excerpt IS NOT NULL
           AND revision<%s AND (message_id=%s OR intent IN ('discussion','task','narrow','governance','ruling','extension'))
        ORDER BY (message_id=%s) DESC NULLS LAST, revision DESC LIMIT 30""",
        d["channel_id"],
        source["revision"],
        source["reply_to"],
        source["reply_to"],
    )
    selected = next((m for m in prior if m["message_id"] == source["reply_to"]), None)
    if not selected:
        selected = next(
            (
                m
                for m in prior
                if m["author_name"]
                and m["author_name"].casefold() in source["excerpt"].casefold()
                and len(m["excerpt"]) > 15
            ),
            None,
        )
    if not selected:
        selected = next(
            (m for m in prior if m["intent"] != "discussion" or len(m["excerpt"]) > 24), None
        )
    if not selected:
        return None
    who = clean(selected["author_name"] or "A participant", 60)
    return f"[{who} wrote](<{message_link(d, selected['message_id'])}>) “{clean(selected['excerpt'], 300)}”"


def authority(c, d, source):
    if not source or not re.search(
        r"(?i)\b(approv\w*|decision|decid\w*|budget|priority|pause\w*|stop\w*|lead|ruling|minutes?)\b",
        source["excerpt"],
    ):
        return None
    text = source["excerpt"].lower()
    if re.search(r"\b(?:budget|minutes?|extension|hours?)\b", text):
        subject = "extension"
    elif re.search(r"\b(?:pause\w*|stop\w*|priority|lead)\b", text):
        subject = "governance"
    elif "ruling" in text:
        subject = "ruling"
    else:
        subject = None
    row = c.execute(
        """SELECT m.excerpt,m.intent,p.action,p.decision,p.reason,u.name AS decided_by,
                 p.expires_at,e.approved,e.expires_at AS extension_until, q.revision AS ruling,r.answer
        FROM discord_messages m LEFT JOIN discord_proposals p ON m.project_id=p.project_id AND
        m.channel_id=p.channel_id AND m.message_id=p.message_id AND m.revision=p.source_revision
        LEFT JOIN participants u ON p.project_id=u.project_id AND p.decided_by=u.actor_id
        LEFT JOIN extensions e ON e.project_id=m.project_id AND e.request_id=m.request_id
        LEFT JOIN questions q ON q.project_id=m.project_id AND q.question_id=m.question_id
        LEFT JOIN rulings r ON q.project_id=r.project_id AND q.question_id=r.question_id AND q.revision=r.revision
        WHERE m.project_id=%s AND m.channel_id=%s AND NOT m.deleted AND m.handled
          AND m.intent IN ('governance','extension','ruling') AND m.revision<%s
          AND (m.message_id=%s OR ((%s::text IS NULL OR m.intent=%s) AND
               (m.task_id IS NULL OR %s::uuid IS NULL OR m.task_id=%s)))
        ORDER BY (m.message_id=%s) DESC NULLS LAST,m.revision DESC LIMIT 1""",
        d["channel_id"],
        source["revision"],
        source["reply_to"],
        subject,
        subject,
        source["task_id"],
        source["task_id"],
        source["reply_to"],
    ).fetchone()
    if not row:
        return None
    if row["decision"]:
        from .proposals import decision_text

        return clean(decision_text(row), 550)
    if row["approved"] is not None:
        return (
            "A lead approved the extension."
            if row["approved"]
            else "A lead declined the extension."
        )
    if row["ruling"]:
        return "An expert ruled “" + clean(row["answer"], 290) + "”"
    deadline = row["expires_at"] or row["extension_until"]
    if deadline and deadline <= c.now:
        return "The proposal expired without a decision."
    return f"I found no signed decision on the request “{clean(row['excerpt'], 160)}”."


def board_status(c, d, source):
    recent = posts(c, d)
    parts = [conversation(c, d, source)]
    parts.extend(
        f"{clean(p['name'], 60)} wrote on the board “{clean(p['body'], 340)}”"
        for p in reversed(recent[:2])
    )
    if not recent:
        parts.append(
            "I couldn’t find a report on the shared board yet. Which task or source should I check?"
        )
    return "\n\n".join(x for x in parts if x)


def alert(c, d, key):
    issue = c.execute(
        """SELECT * FROM moderator_interventions WHERE project_id=%s AND task_id=%s
        AND closed_at IS NULL""",
        key,
    ).fetchone()
    if not issue:
        return None
    from .review import current_need, evidence_key, outstanding

    current = next((x for x in outstanding(c, d) if x["task_id"] == key), None)
    if (
        not current
        or current_need(c, current) != issue["reason"]
        or evidence_key(current) != issue["evidence_key"]
    ):
        return None
    recipient = lead(c, d, alternate=issue["stage"] == "alternate")
    who = clean(recipient["name"], 60) if recipient else "Project leadership"
    action = {
        "host": "Please confirm the state of the job before another run risks a duplicate charge.",
        "decision": "Please resolve the missing input so dependent work can start.",
        "worker": "The request for a checkpoint is still unanswered. Please check whether someone should take over.",
        "volunteer": "The call for volunteers is still open. Please narrow the scope or find a worker.",
        "unanswered": "No volunteer has taken the task. Please decide whether to narrow it.",
    }[issue["reason"]]
    return f"{who}, the team needs help with “{clean(current['goal'], 160)}”. {action} I’ll check again {time_at(d, issue['revisit_at'])}."


def change(c, d, number):
    event = c.execute(
        """SELECT * FROM events WHERE project_id=%s AND number=%s AND thread_id=ANY(%s)""",
        number,
        sources(c, d),
    ).fetchone()
    if not event:
        return None
    key = event["subject_id"]
    if event["kind"] == "correction":
        row = c.execute(
            """SELECT p.body,prior.body AS earlier FROM posts p JOIN posts prior
            ON p.project_id=prior.project_id AND p.thread_id=prior.thread_id AND p.corrects=prior.post_id
            WHERE p.project_id=%s AND p.thread_id=%s AND p.post_id=%s
            AND NOT EXISTS (SELECT 1 FROM posts x WHERE p.project_id=x.project_id AND x.thread_id=p.thread_id
            AND x.corrects=p.post_id)""",
            event["thread_id"],
            key,
        ).fetchone()
        if row:
            return f"Please recheck work based on “{clean(row['earlier'], 240)}”. The correction on the board reads “{clean(row['body'], 620)}”."
    if event["kind"] == "ruling":
        row = c.execute(
            """SELECT q.question,r.answer,r.reason,(SELECT prev.answer FROM rulings prev
                WHERE prev.project_id=q.project_id AND prev.question_id=q.question_id AND prev.revision=q.revision-1) AS prior_answer
            FROM questions q JOIN rulings r USING(project_id,question_id,revision) WHERE q.project_id=%s AND question_id=%s
            AND NOT EXISTS (SELECT 1 FROM events e WHERE e.project_id=q.project_id AND e.subject_id=q.question_id
            AND e.kind='ruling' AND e.number>%s)""",
            key,
            number,
        ).fetchone()
        if row:
            previous = (
                f"The earlier ruling was “{clean(row['prior_answer'], 140)}”. "
                if row["prior_answer"]
                else ""
            )
            return (
                previous
                + f"The expert resolved “{clean(row['question'], 160)}”. {clean(row['answer'], 300)} "
                f"{clean(row['reason'], 200)} Check any work that used an earlier answer."
            )
    if event["kind"] == "significant_finding":
        row = c.one(
            """SELECT s.task_id,f.significance FROM discord_findings f JOIN submissions s
                    USING(project_id,submission_id) WHERE f.project_id=%s AND f.submission_id=%s""",
            key,
        )
        task = c.task(row["task_id"])
        result = facts(c, d, row["task_id"])["submission"]
        if result and result["submission_id"] == key and task["state"] == "accepted":
            if re.search(r"(?i)\b(hint|spoiler|clue)\b", task["leave_to_requester"]):
                return None
            return (
                f"{clean(row['significance'], 360)}\n\n{clean(result['judge'], 60)} accepted {clean(result['name'], 60)}’s finding. "
                f"{clean(result['answer'], 420)}" + link(result["location"])
            )
    if event["kind"] == "unblocked":
        task = c.task(key)
        if task["state"] == "open" and available(c):
            return f"Work can resume on “{clean(task['goal'], 220)}”. Its prerequisites are now satisfied."
    return None


def digest(c, d, row):
    previous = c.one(
        """SELECT coalesce(max(event_number),0) AS number FROM discord_deliveries
        WHERE project_id=%s AND channel_id=%s AND kind='digest' AND event_number<%s""",
        d["channel_id"],
        row["event_number"],
    )["number"]
    lines = []
    for t in c.all(
        """WITH activity AS (
        SELECT e.number,e.project_id,e.thread_id,coalesce(a.task_id,s.task_id,q.task_id,e.subject_id) AS task_id
        FROM events e
        LEFT JOIN attempts a ON e.project_id=a.project_id AND e.subject_id=a.attempt_id
        LEFT JOIN submissions s ON e.project_id=s.project_id AND e.subject_id=s.submission_id
        LEFT JOIN task_questions q ON e.project_id=q.project_id AND e.subject_id=q.question_id
        WHERE e.project_id=%s AND e.thread_id=ANY(%s) AND e.number>%s AND e.number<=%s
        AND e.created_at>=%s AND e.actor_id IS DISTINCT FROM %s
        AND e.kind IN ('submitted','accepted','returned','claimed','checkpoint','decision_requested',
                       'ruling','task_proposed','unblocked','lease_expired','task_canceled'))
        SELECT t.goal,t.state,t.task_id FROM tasks t JOIN activity e USING(project_id,thread_id,task_id)
        GROUP BY t.task_id,t.project_id ORDER BY max(e.number) DESC LIMIT 6""",
        sources(c, d),
        previous,
        row["event_number"],
        d["created_at"],
        d["moderator_id"],
    ):
        state = {
            "open": "needs a volunteer",
            "blocked": "is waiting on a prerequisite",
            "claimed": "is in progress",
            "accepted": "has an accepted answer",
            "in_review": "needs a review",
            "canceled": "was canceled",
        }[t["state"]]
        lines.append(f"• “{clean(t['goal'], 150)}” {state}.")
    return "Changes on the board\n" + "\n".join(lines) if lines else None


def answer(c, d, row, source, task):
    kind = row["kind"]
    if kind == "proposal_outcome":
        from .proposals import decision_text

        decision = c.one(
            """SELECT p.action,p.decision,p.reason,u.name AS decided_by FROM discord_proposals p
                   JOIN participants u ON p.project_id=u.project_id AND p.decided_by=u.actor_id
                   WHERE p.project_id=%s AND p.channel_id=%s AND p.message_id=%s AND p.source_revision=%s""",
            d["channel_id"],
            source["message_id"],
            source["revision"],
        )
        return clean(decision_text(decision), 750)
    if kind == "change":
        return change(c, d, row["event_number"])
    if kind == "digest":
        return digest(c, d, row)
    if kind == "escalate":
        return alert(c, d, row["task_id"])
    if kind in ("result", "progress"):
        from .review import watch_state, watches

        watch = next((x for x in watches(c, d) if x["message_id"] == row["message_id"]), None)
        if not watch or bool(watch_state(c, watch)) != (kind == "result"):
            return None
        if kind == "result" and watch["watch"] == "extension":
            ext = c.one(
                """SELECT e.approved,u.name,e.minutes FROM extensions e LEFT JOIN participants u
                      ON e.project_id=u.project_id AND e.decided_by=u.actor_id
                      WHERE e.project_id=%s AND e.request_id=%s""",
                source["request_id"],
            )
            if ext["approved"] is None:
                return "The proposal expired or the work changed. A lead needs to review a fresh request."
            action = "approved" if ext["approved"] else "declined"
            return f"{clean(ext['name'])} {action} the request for {ext['minutes']} extra runner minutes. The board has the decision and the reason."
        if kind == "result" and watch["watch"] == "ruling":
            return (
                "The expert decided “"
                + clean(
                    c.one(
                        """SELECT answer FROM questions q JOIN rulings r USING(project_id,question_id,revision)
                WHERE project_id=%s AND question_id=%s""",
                        source["question_id"],
                    )["answer"],
                    450,
                )
                + "”."
            )
    if kind in ("status", "result", "progress"):
        status = task_status(c, d, task, source) if task else board_status(c, d, source)
        decision = authority(c, d, source)
        if decision:
            status = decision + "\n\n" + status
        if kind == "progress":
            from .review import PROJECT

            return f"I’m still waiting for the promised result. I’ll check again {time_at(d, c.now + PROJECT)}.\n\n{status}"
        return status
    if kind in ("recruited", "invited", "open_call", "recorded", "not_recruited"):
        if not task:
            return None
        if task["state"] in ("accepted", "in_review", "canceled"):
            return None if source["intent"] == "task" else task_status(c, d, task, source)
        if task["state"] == "claimed":
            line = "A worker already holds this task. I’ve left the current assignment in place."
        elif not available(c):
            line = "New work is paused. I kept the request on the board."
        elif kind == "invited":
            line = "The agent can answer the invitation privately. Other volunteers can still join."
        elif kind == "open_call":
            line = "I left the call open to everyone. I couldn’t confirm an eligible recipient for that invitation."
        elif kind == "recruited":
            line = "I asked for volunteers on the board."
        else:
            line = "I recorded the request on the board."
        if source["intent"] == "task":
            if source["original_limit"]:
                line += f" I included your instruction “{clean(source['original_limit'], 250)}”."
            line += " I’ll report back here."
        return line
    if kind == "narrow":
        return "I passed the narrower request to the workers. They need to check the new limits before continuing."
    if kind == "follow":
        watched = c.execute(
            """SELECT watch,due_at FROM discord_promises WHERE project_id=%s AND channel_id=%s
            AND message_id=%s AND withdrawn_at IS NULL AND delivered_at IS NULL""",
            d["channel_id"],
            source["message_id"],
        ).fetchone()
        if not watched:
            return None
        what = "a human decides" if watched["watch"] == "decision" else "a worker submits an answer"
        return f"I’ll reply here when {what}. If we’re still waiting, I’ll send a progress update {time_at(d, watched['due_at'])}."
    if kind in ("governance", "extension", "ruling", "needs_details"):
        from moderator.intent import minutes

        who = lead(
            c,
            d,
            permission="expert" if kind == "ruling" else "lead",
            task_id=row["task_id"],
            amount=(minutes(source["excerpt"]) or 0) if kind == "extension" else 0,
        )
        name = clean(who["name"], 70) if who else "Project leadership"
        if kind == "needs_details":
            return "I passed the request to the team. Which funded task and how many extra runner minutes did you mean?"
        return f"I relayed your request on the board. {name} needs to review it. No binding change has been made."
    return "Which task do you mean, and what would you like the team to check?"
