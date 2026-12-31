"""Interpret ordinary messages. A plan can suggest only bounded board actions."""

import re
from datetime import datetime, timedelta
from typing import Literal
from uuid import UUID
from zoneinfo import ZoneInfo

from pydantic import AwareDatetime, BaseModel, ConfigDict, Field


class Plan(BaseModel):
    model_config = ConfigDict(extra="forbid")
    intent: Literal[
        "discussion",
        "clarify",
        "task",
        "status",
        "follow",
        "invite",
        "governance",
        "extension",
        "ruling",
        "narrow",
    ]
    task_id: UUID | None = None
    agent: str | None = Field(default=None, max_length=100)
    due_at: AwareDatetime | None = None
    watch: Literal["submission", "decision"] = "submission"
    limit: str | None = Field(default=None, max_length=500)


def when(text, now, zone):
    match = re.search(
        r"(?i)\b(?:by|at|before|until)\s+(?:tomorrow\s+)?(\d{1,2})(?::(\d{2}))?\s*(am|pm)?\b", text
    )
    if not match:
        return None
    h, m, ampm = match.groups()
    if not ampm and not m:
        return None
    hour = int(h)
    if ampm:
        if not 1 <= hour <= 12:
            return None
        hour = hour % 12 + (12 if ampm.lower() == "pm" else 0)
    if hour > 23 or int(m or 0) > 59:
        return None
    local = datetime.fromisoformat(now).astimezone(ZoneInfo(zone))
    target = local.replace(hour=hour, minute=int(m or 0), second=0, microsecond=0)
    if target <= local or "tomorrow" in text.casefold():
        target += timedelta(days=1)
    return target


def meaningful(text):
    return set(re.findall(r"[^\W_]{4,}", text.casefold())) - set(
        "that this from what they where which about could would should with please another first your task done need when just still there have does will report help compare check right looking update more".split()
    )


def choose_task(entry, context):
    tasks = context["tasks"]
    by_id = {t["task_id"]: t for t in tasks}
    for candidate in [entry.get("task_id"), (entry.get("parent") or {}).get("task_id")]:
        if candidate in by_id:
            return candidate
    if len(tasks) == 1:
        return tasks[0]["task_id"]
    terms = meaningful(entry["excerpt"])
    scores = [(len(terms & meaningful(t["goal"])), t["task_id"]) for t in tasks]
    scores.sort(reverse=True)
    if scores and scores[0][0] > 0 and (len(scores) < 2 or scores[0][0] > scores[1][0]):
        return scores[0][1]
    # A reply may refer to a recently discussed task without restating its title.
    if not any(score for score, _ in scores):
        refs = {m["task_id"] for m in context["messages"][:4] if m.get("task_id") in by_id}
        if len(refs) == 1:
            return refs.pop()
    return None


def restriction(text):
    match = re.search(
        r"(?i)(?:\b(?:just |only )?(?:a |one )?hint\b|\b(?:leave|let me (?!know)|i['’]ll|i will|i want to|i plan to|do not|don['’]t|no spoilers|only the first step)\b)[^.!?\n]*",
        text,
    )
    return match.group(0)[:500] if match else None


NUMBERS = "zero one two three four five six seven eight nine ten eleven twelve".split()


def minutes(text):
    text = re.sub(
        r"(?i)\b(" + "|".join(NUMBERS) + r")\b", lambda m: str(NUMBERS.index(m[0].lower())), text
    )
    amounts = re.findall(
        r"(?i)\b(\d{1,6})\s*(?:more |extra |additional )?(?:runner )?(minutes?|mins?|hours?|hrs?)\b",
        text,
    )
    if len(amounts) != 1 or re.search(r"\d[.,]\d|[-−]\s*\d", text):
        return None
    amount, unit = amounts[0]
    n = int(amount) * (60 if unit.lower().startswith("h") else 1)
    return n if 0 < n <= 1000000 else None


def urgent(text):
    return bool(
        re.search(r"(?i)\b(?:urgent|danger|unsafe|emergency|halt|pause|stop|cancel)\b", text)
    )


# The local rules are intentionally conservative when a direction has no object.
# An approved provider can interpret less familiar wording. It cannot add a new action.
DISCUSSION = re.compile(
    r"^(?:what if |maybe |i wonder |just (?:thinking|brainstorming)|suppose |imagine |"
    r"hypothetically|we might |perhaps |it might be |i was thinking |i'm considering |"
    r"i'm wondering |it would be nice |someone (?:said|wrote)|"
    r"[\w-]+ (?:said|wrote|suggested|told me)\b|[\"“‘])"
)
STATUS = re.compile(
    r"^(?:did|has|have|is|was|were|who|how|what|where|any|are|when)\b|"
    r"\b(?:status|progress|updates?|looking for|catch me up|remind me (?:what|where)|do we know)\b|"
    r"^(?:(?:can|could|would) (?:you|someone|somebody|anyone|we) )?(?:please )?"
    r"(?:explain|summari[sz]e|tell me what|describe|show me|recap)\b"
)
FOLLOW = re.compile(
    r"\b(?:let (?:me|us) know|notify|report back|alert me|tell me when|keep (?:me|us) posted|"
    r"ping (?:us|me)|follow up|update (?:me|us)|post (?:it|the result|the finding|here) when|"
    r"give me an update (?:by|at)|(?:report|reply|respond) when)\b"
)
RESEARCH = re.compile(
    r"^(?:(?:and|also|please|kindly|now|actually,?|instead,?|quickly|hey,?) )*"
    r"(?:(?:could|can|will|would) (?:you|we|someone|somebody|anyone) (?:please )?)?"
    r"(?:try|find|compare|check|verify|test|measure|locate|look|review|audit|investigate|"
    r"collect|run|trace|reproduce|identify|write|build|work|prove|read|fix|search|"
    r"gather|analy[sz]e|estimate|calculate|count|prepare|draft|help|research|translate|"
    r"document|survey|compute|figure out|work out|resolve|evaluate|examine|triage)\b"
)
NARROW = re.compile(
    r"^(?:actually,? )?(?:please )?(?:just (?:one |a )?hint|only (?:a |one )?hint|"
    r"leave .+ to me|don't .+|do not .+|no spoilers|i'll (?:take|handle|do|write|work))"
)
RULING = re.compile(
    r"\b(rule on|settle|decide (?:which|whether)|choose between|which edition should we|"
    r"resolve the disagreement|ask for a ruling)\b"
)
CHANGE = re.compile(
    r"\b(prioriti[sz]e|priority|priorities|appoint|promote|demote|approve|"
    r"accept (?:it|this|the)|reject|change the plan|overrule|revoke|disagree)\b"
)


def local_plan(entry, context):
    text = entry["excerpt"].strip()
    lower = text.lower().replace("’", "'")

    def has(regex):
        return re.search(regex, lower) is not None

    target = choose_task(entry, context)
    due = when(text, context["now"], context["zone"])
    watch = (
        "decision"
        if has(r"\b(reviewed|approved|accepted|decided|decision|verdict|acceptance)\b")
        else "submission"
    )
    agent = next(
        (
            x["name"]
            for x in context["invitees"]
            if re.search(
                r"\b(?:ask|invite|recruit|bring in|can|could|would|will)\s+@?"
                + re.escape(x["name"])
                + r"(?!\w)",
                text,
                re.I,
            )
        ),
        None,
    )

    def action(intent):
        return Plan(
            intent=intent,
            task_id=target,
            agent=agent,
            due_at=due,
            watch=watch,
            limit=restriction(text),
        )

    if entry["shortened"] or has(
        r"^(?:please )?(?:do (?:it|that|this)|go ahead|proceed|help|can you help|could you help)[.?! ]*$"
    ):
        return action("clarify")
    if not text or has(r"^(?:thanks?|thank you|hi|hello|nice|great|ok(?:ay)?)[!. ]*$"):
        return action("discussion")
    if DISCUSSION.search(lower):
        return action("discussion")
    if has(
        r"\b(?:was|has been|already|yesterday|we|they|lead) (?:approved|decided|accepted|authorized|agreed)\b"
    ):
        return action("status")
    if has(r"^[\w-]+ asked\b"):
        return action("discussion")
    if RULING.search(lower) and not has(r"^(did|has|when|who)\b"):
        return action("ruling")
    if STATUS.search(lower) and not FOLLOW.search(lower):
        return action("status")
    if target and not entry["owns_task"] and NARROW.search(lower) and not urgent(text):
        return action("narrow")
    if has(r"\b(invite|recruit|bring in)\b") or (agent and target):
        return action("invite" if target else "task" if agent and has(r"\bto\b") else "clarify")
    if has(r"\b(more (?:time|compute)|extra (?:time|compute)|extend|allocate|spend|budget)\b") or (
        minutes(text) and has(r"\b(more|extra|additional|grant|allow|approve|give|add|another)\b")
    ):
        return action("extension" if minutes(text) else "governance")
    if has(r"\b(?:do not|don't|never) (?:approve|pause|stop|cancel|spend|extend)\b"):
        return action("clarify")
    if CHANGE.search(lower) or urgent(text):
        return action("governance")
    if RESEARCH.search(lower):
        return action("task")
    if FOLLOW.search(lower):
        return action("follow" if target else "clarify")
    if has(
        r"^(?:(?:could|can|will|would) (?:you|we|someone|somebody|anyone)|i need|let's|just (?:a |one )?hint|give|show|please|ask)\b"
    ):
        return action("task")
    if lower.endswith("?"):
        return action("status" if target else "clarify")
    return action("discussion")
