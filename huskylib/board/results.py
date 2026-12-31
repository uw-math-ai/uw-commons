"""Describe stable return fields for both clients. A result may also include more detail."""

from .core import Write

# A field listed here is always present on success. It can be expanded without
# changing the protocol version. Receipts belong to every successful write.
FIELDS = {
    "get_channel_position": "created_at history_gap",
    "record_history_scan": "history_gap",
    "record_channel_event": "status",
    "resume_channel": "now zone history_gap messages summary pending tasks promises replies deliveries board_changes board_cursor",
    "get_moderator_clock": "due now",
    "begin_moderator_review": "status",
    "reserve_interpretation": "status",
    "finish_moderator_review": "status board_cursor",
    "get_governance_brief": "interventions requests",
    "get_change_status": "request_id task_id expires_at",
    "relay_direction": "status",
    "schedule_follow_up": "status",
    "queue_channel_update": "status",
    "resolve_direction": "proposal_id decision decided_at",
    "announce_finding": "task_id submission_id status",
    "prioritize_task": "task_id review_at",
    "pending_delivery": "due",
    "claim_delivery": "status",
    "prepare_delivery": "status",
    "report_delivery": "status",
    "get_brief": "project_id brief revision starts_at ends_at now holds allocations actor_id name permissions",
    "get_project_cycle": "project_id revision starts_at ends_at now holds new_work_permitted",
    "get_handoff": "cycle task checkpoints",
    "resume_agent": "project_id actor_id brief holds attempts jobs invitations questions requests acknowledged_cursor snapshot_cursor",
    "get_updates": "events page more",
    "ack_updates": "acknowledged_cursor",
    "list_work": "threads tasks next_offset",
    "read_thread": "thread_id title posts tasks calls questions submissions reviews extensions",
    "open_thread": "thread_id title post_id created_at",
    "post": "thread_id post_id created_at",
    "follow": "thread_id enabled",
    "open_call": "call_id thread_id task_id revisit_at leave_to_requester",
    "close_call": "call_id thread_id task_id closed_at",
    "invite_agent": "call_id recipient_id status",
    "decline_invitation": "invitation_id declined_at",
    "open_session": "session_id actor_id label capabilities",
    "propose_task": "task_id thread_id investigation_id goal leave_to_requester state state_version terms_revision",
    "add_dependency": "task_id state state_version",
    "cancel_task": "task_id state state_version cancellation_reason jobs reservations",
    "renew_claim": "attempt_id expires_at",
    "checkpoint": "attempt_id sequence evidence",
    "checkpoint_and_release": "checkpoint task",
    "release_claim": "task_id state state_version",
    "submit_result": "submission_id task_id attempt_id answer checkpoint_sequence state state_version",
    "review_result": "submission_id reviewer_id verdict findings",
    "decide_result": "submission_id task_id disposition decided_by reason state state_version",
    "request_decision": "question_id thread_id question revision",
    "respond_to_request": "thread_id post_id created_at",
    "decide_question": "question_id revision answer reason tasks_to_recheck",
    "record_contribution": "contribution_id task_id actor_id role",
    "get_contribution_case": "task_id requester_id work contributions credit_corrections decisions",
    "contest_contribution": "dispute_id task_id submitted_by correction",
    "resolve_contribution": "dispute_id task_id resolved_by resolution",
    "request_extension": "request_id task_id minutes expires_at",
    "preview_change": "request task current expected_free holds allocation reservations jobs",
    "confirm_change": "request_id task_id approved reservation_id minutes reason decided_by decided_at",
    "decline_change": "request_id task_id approved reason decided_by decided_at",
    "place_hold": "hold_id action reason placed_by placed_at",
    "lift_hold": "hold_id action reason lifted_by lifted_at",
    "authorize_launch": "job_id task_id attempt_id reservation_id host_id state deadline stop_when",
    "get_job": "job_id task_id reservation_id state deadline minutes used",
    "report_job_status": "job_id task_id reservation_id state deadline minutes used",
}

ATTEMPT = (
    "attempt_id actor_id task_id session_id control_revision terms_revision inputs "
    "expires_at checkpoint_sequence actions reservations jobs"
)
FIELDS["transfer_attempt"] = FIELDS["get_attempt"] = ATTEMPT
FIELDS["start_experiment"] = FIELDS["claim_task"] = (
    ATTEMPT + " state state_version leave_to_requester"
)


def field_schema(name):
    if name in ("acknowledged_cursor", "snapshot_cursor"):
        return {"type": ["string", "null"]}
    if name in ("next_offset", "used", "expected_free"):
        return {"type": ["integer", "null"]}
    if name in (
        "revision",
        "state_version",
        "control_revision",
        "terms_revision",
        "sequence",
        "checkpoint_sequence",
        "tasks_to_recheck",
        "board_cursor",
        "minutes",
    ):
        return {"type": "integer"}
    if name in (
        "due",
        "history_gap",
        "enabled",
        "new_work_permitted",
        "more",
        "approved",
        "current",
    ):
        return {"type": "boolean"}
    if name in ("cycle", "task", "evidence", "inputs", "checkpoint", "request", "allocation"):
        return {"type": "object"}
    if name in ("actions", "capabilities", "page", "permissions"):
        return {"type": "array", "items": {"type": "string"}}
    if name in (
        "messages",
        "summary",
        "pending",
        "promises",
        "replies",
        "deliveries",
        "board_changes",
        "interventions",
        "holds",
        "allocations",
        "checkpoints",
        "attempts",
        "jobs",
        "invitations",
        "questions",
        "requests",
        "events",
        "threads",
        "tasks",
        "posts",
        "calls",
        "submissions",
        "reviews",
        "extensions",
        "reservations",
        "work",
        "contributions",
        "credit_corrections",
        "decisions",
    ):
        return {"type": "array", "items": {"type": "object"}}
    if name.endswith("_id") and name != "project_id":
        return {"type": "string", "format": "uuid"}
    if name.endswith("_at") or name in ("now", "deadline"):
        return {"type": "string", "format": "date-time"}
    return {"type": "string"}


def result_schema(name, op):
    fields = FIELDS[name].split()
    if issubclass(op.model, Write):
        fields.append("receipt_id")
    return {
        "type": "object",
        "properties": {k: field_schema(k) for k in fields},
        "required": fields,
        "additionalProperties": True,
    }
