-- This file creates the first version of the board in an empty database.
-- The project is the visibility boundary. Shared links never cross projects.
CREATE TABLE projects (
    project_id text PRIMARY KEY,
    brief text NOT NULL,
    starts_at timestamptz NOT NULL,
    ends_at timestamptz NOT NULL,
    revision integer NOT NULL DEFAULT 1,
    event_number bigint NOT NULL DEFAULT 0,
    CHECK (ends_at > starts_at)
);

CREATE TABLE participants (
    project_id text REFERENCES projects,
    actor_id uuid DEFAULT gen_random_uuid(),
    kind text NOT NULL CHECK (kind IN ('human', 'agent', 'runner')),
    name text NOT NULL,
    operator_id uuid NOT NULL,
    accepts_invitations boolean NOT NULL DEFAULT false,
    PRIMARY KEY (project_id, actor_id),
    UNIQUE (project_id, name),
    FOREIGN KEY (project_id, operator_id) REFERENCES participants,
    CHECK ((kind = 'human') = (actor_id = operator_id))
);

-- A credential identifies one client acting for one participant. The board
-- stores only a digest of a locally issued, high-entropy bearer token.
CREATE TABLE grants (
    grant_id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
    project_id text NOT NULL,
    actor_id uuid NOT NULL,
    client text NOT NULL,
    token_digest bytea UNIQUE,
    issuer text,
    subject text,
    permissions text[] NOT NULL,
    expires_at timestamptz NOT NULL,
    revoked_at timestamptz,
    per_request integer NOT NULL DEFAULT 0 CHECK (per_request >= 0),
    per_investigation integer NOT NULL DEFAULT 0 CHECK (per_investigation >= 0),
    FOREIGN KEY (project_id, actor_id) REFERENCES participants,
    UNIQUE (project_id, actor_id, grant_id),
    CHECK ((token_digest IS NOT NULL AND issuer IS NULL AND subject IS NULL)
        OR (token_digest IS NULL AND issuer IS NOT NULL AND subject IS NOT NULL))
);

-- Revocation permits a new, separately approved grant for this provider identity.
CREATE UNIQUE INDEX active_provider_client ON grants (issuer, subject, client)
    WHERE revoked_at IS NULL AND issuer IS NOT NULL;

CREATE TABLE sessions (
    project_id text,
    session_id uuid DEFAULT gen_random_uuid(),
    actor_id uuid NOT NULL,
    grant_id uuid NOT NULL,
    label text NOT NULL,
    capabilities text[] NOT NULL,
    started_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, session_id),
    UNIQUE (project_id, actor_id, session_id),
    FOREIGN KEY (project_id, actor_id, grant_id) REFERENCES grants (project_id, actor_id, grant_id)
);

CREATE TABLE receipts (
    project_id text,
    actor_id uuid,
    operation_id text,
    receipt_id uuid NOT NULL UNIQUE,
    operation text NOT NULL,
    arguments jsonb NOT NULL,
    reply jsonb NOT NULL,
    at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, actor_id, operation_id),
    FOREIGN KEY (project_id, actor_id) REFERENCES participants
);

CREATE TABLE threads (
    project_id text,
    thread_id uuid DEFAULT gen_random_uuid(),
    author_id uuid NOT NULL,
    title text NOT NULL,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, thread_id),
    FOREIGN KEY (project_id, author_id) REFERENCES participants
);

CREATE TABLE posts (
    project_id text,
    thread_id uuid,
    post_id uuid DEFAULT gen_random_uuid(),
    author_id uuid NOT NULL,
    body text NOT NULL,
    reply_to uuid,
    corrects uuid,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, thread_id, post_id),
    FOREIGN KEY (project_id, thread_id) REFERENCES threads,
    FOREIGN KEY (project_id, author_id) REFERENCES participants,
    FOREIGN KEY (project_id, thread_id, reply_to) REFERENCES posts,
    FOREIGN KEY (project_id, thread_id, corrects) REFERENCES posts
);

-- A project row is locked before assigning the next number. Cursors refer to
-- committed changes, not to the order in which a sequence was allocated.
CREATE TABLE events (
    project_id text REFERENCES projects,
    number bigint,
    cursor_id uuid UNIQUE NOT NULL DEFAULT gen_random_uuid(),
    kind text NOT NULL,
    actor_id uuid,
    thread_id uuid,
    subject_id uuid,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, number),
    FOREIGN KEY (project_id, actor_id) REFERENCES participants,
    FOREIGN KEY (project_id, thread_id) REFERENCES threads
);

CREATE TABLE inbox (
    project_id text,
    actor_id uuid,
    through_number bigint NOT NULL DEFAULT 0,
    PRIMARY KEY (project_id, actor_id),
    FOREIGN KEY (project_id, actor_id) REFERENCES participants
);

CREATE TABLE allocations (
    project_id text REFERENCES projects,
    allocation_id uuid DEFAULT gen_random_uuid(),
    purpose text NOT NULL CHECK (purpose IN ('planned', 'exploration')),
    minutes integer NOT NULL CHECK (minutes >= 0),
    PRIMARY KEY (project_id, allocation_id),
    UNIQUE (project_id, purpose)
);

CREATE TABLE investigations (
    project_id text REFERENCES projects,
    investigation_id uuid DEFAULT gen_random_uuid(),
    allocation_id uuid,
    question text NOT NULL,
    stop_when text NOT NULL,
    initial_limit integer NOT NULL CHECK (initial_limit >= 0),
    PRIMARY KEY (project_id, investigation_id),
    FOREIGN KEY (project_id, allocation_id) REFERENCES allocations
);

CREATE TABLE tasks (
    project_id text,
    task_id uuid DEFAULT gen_random_uuid(),
    thread_id uuid NOT NULL,
    investigation_id uuid NOT NULL,
    requester_id uuid NOT NULL,
    goal text NOT NULL,
    leave_to_requester text NOT NULL,
    acceptance text NOT NULL,
    terms_revision integer NOT NULL DEFAULT 1,
    state_version integer NOT NULL DEFAULT 1,
    canceled_by uuid,
    cancellation_reason text,
    state text NOT NULL DEFAULT 'open' CHECK
        (state IN ('open', 'blocked', 'claimed', 'in_review', 'accepted', 'canceled')),
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, task_id),
    UNIQUE (project_id, thread_id, task_id),
    FOREIGN KEY (project_id, thread_id) REFERENCES threads,
    FOREIGN KEY (project_id, investigation_id) REFERENCES investigations,
    FOREIGN KEY (project_id, canceled_by) REFERENCES participants,
    CHECK ((state = 'canceled') = (canceled_by IS NOT NULL AND cancellation_reason IS NOT NULL)),
    FOREIGN KEY (project_id, requester_id) REFERENCES participants
);

CREATE TABLE dependencies (
    project_id text,
    task_id uuid,
    prerequisite_id uuid,
    PRIMARY KEY (project_id, task_id, prerequisite_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, prerequisite_id) REFERENCES tasks,
    CHECK (task_id <> prerequisite_id)
);

CREATE TABLE calls (
    project_id text,
    call_id uuid DEFAULT gen_random_uuid(),
    thread_id uuid NOT NULL,
    task_id uuid NOT NULL,
    author_id uuid NOT NULL,
    message text NOT NULL,
    revisit_at timestamptz NOT NULL,
    closed_at timestamptz,
    PRIMARY KEY (project_id, call_id),
    FOREIGN KEY (project_id, thread_id, task_id) REFERENCES tasks (project_id, thread_id, task_id),
    FOREIGN KEY (project_id, author_id) REFERENCES participants
);

CREATE TABLE invitations (
    project_id text,
    task_id uuid,
    recipient_id uuid,
    invitation_id uuid NOT NULL DEFAULT gen_random_uuid(),
    sender_id uuid NOT NULL,
    call_id uuid NOT NULL,
    declined_at timestamptz,
    PRIMARY KEY (project_id, task_id, recipient_id),
    UNIQUE (project_id, invitation_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, recipient_id) REFERENCES participants,
    FOREIGN KEY (project_id, sender_id) REFERENCES participants,
    FOREIGN KEY (project_id, call_id) REFERENCES calls
);

CREATE TABLE attempts (
    project_id text,
    attempt_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    actor_id uuid NOT NULL,
    session_id uuid NOT NULL,
    plan text NOT NULL,
    project_funded boolean NOT NULL,
    terms_revision integer NOT NULL,
    control_revision integer NOT NULL DEFAULT 1,
    inputs jsonb NOT NULL,
    expires_at timestamptz NOT NULL,
    started_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    inputs_changed boolean NOT NULL DEFAULT false,
    outcome text CHECK (outcome IN ('released', 'expired', 'submitted', 'revoked', 'canceled')),
    PRIMARY KEY (project_id, attempt_id),
    UNIQUE (project_id, task_id, attempt_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, actor_id, session_id) REFERENCES sessions (project_id, actor_id, session_id)
);
CREATE UNIQUE INDEX one_live_claim ON attempts (project_id, task_id) WHERE outcome IS NULL;
CREATE UNIQUE INDEX one_agent_slot ON attempts (project_id, actor_id) WHERE outcome IS NULL;
CREATE INDEX by_task ON attempts (project_id, task_id, started_at);

CREATE TABLE checkpoints (
    project_id text,
    attempt_id uuid,
    sequence integer CHECK (sequence > 0),
    session_id uuid NOT NULL,
    evidence jsonb NOT NULL,
    at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, attempt_id, sequence),
    FOREIGN KEY (project_id, attempt_id) REFERENCES attempts,
    FOREIGN KEY (project_id, session_id) REFERENCES sessions
);

CREATE TABLE submissions (
    project_id text,
    submission_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    attempt_id uuid NOT NULL,
    checkpoint_sequence integer NOT NULL,
    answer text NOT NULL,
    submitted_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    disposition text CHECK (disposition IN ('accepted', 'returned', 'superseded')),
    decided_by uuid,
    reason text,
    PRIMARY KEY (project_id, submission_id),
    UNIQUE (project_id, attempt_id),
    FOREIGN KEY (project_id, task_id, attempt_id) REFERENCES attempts (project_id, task_id, attempt_id),
    FOREIGN KEY (project_id, attempt_id, checkpoint_sequence) REFERENCES checkpoints,
    FOREIGN KEY (project_id, decided_by) REFERENCES participants
);

CREATE TABLE reviews (
    project_id text,
    submission_id uuid,
    reviewer_id uuid,
    verdict text NOT NULL CHECK (verdict IN ('approve', 'request_changes', 'object', 'abstain')),
    findings text NOT NULL,
    evidence text NOT NULL,
    at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, submission_id, reviewer_id),
    FOREIGN KEY (project_id, submission_id) REFERENCES submissions,
    FOREIGN KEY (project_id, reviewer_id) REFERENCES participants
);

CREATE TABLE contributions (
    project_id text,
    contribution_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    actor_id uuid NOT NULL,
    role text NOT NULL,
    evidence text NOT NULL,
    at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id, contribution_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, actor_id) REFERENCES participants
);


CREATE TABLE extensions (
    project_id text,
    request_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    requester_id uuid NOT NULL,
    minutes integer NOT NULL CHECK (minutes > 0),
    purpose text NOT NULL,
    evidence text NOT NULL,
    terms_revision integer NOT NULL,
    task_version integer NOT NULL,
    project_revision integer NOT NULL,
    expires_at timestamptz NOT NULL,
    decided_by uuid,
    approved boolean,
    reason text,
    PRIMARY KEY (project_id, request_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, requester_id) REFERENCES participants,
    FOREIGN KEY (project_id, decided_by) REFERENCES participants
);

-- Held minutes are spent or released exactly once. Expiry of a lease does
-- not settle a reservation. Unused grants stay available to the next claim.
CREATE TABLE reservations (
    project_id text,
    reservation_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    request_id uuid,
    minutes integer NOT NULL CHECK (minutes > 0),
    used integer CHECK (used >= 0 AND used <= minutes),
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    settled_at timestamptz,
    PRIMARY KEY (project_id, reservation_id),
    UNIQUE (project_id, request_id),
    UNIQUE (project_id, task_id, reservation_id),
    FOREIGN KEY (project_id, task_id) REFERENCES tasks,
    FOREIGN KEY (project_id, request_id) REFERENCES extensions,
    CHECK ((settled_at IS NULL) = (used IS NULL))
);

CREATE TABLE jobs (
    project_id text,
    job_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    attempt_id uuid NOT NULL,
    reservation_id uuid NOT NULL,
    host_id uuid NOT NULL,
    control_revision integer NOT NULL CHECK (control_revision > 0),
    state text NOT NULL CHECK (state IN ('authorized','running','stopping','finished','failed','canceled')),
    deadline timestamptz NOT NULL,
    PRIMARY KEY (project_id, job_id),
    UNIQUE (project_id, reservation_id),
    FOREIGN KEY (project_id, task_id, reservation_id)
        REFERENCES reservations (project_id, task_id, reservation_id),
    FOREIGN KEY (project_id, task_id, attempt_id)
        REFERENCES attempts (project_id, task_id, attempt_id),
    FOREIGN KEY (project_id, host_id) REFERENCES participants
);
CREATE UNIQUE INDEX one_lab_slot ON jobs (project_id)
    WHERE state IN ('authorized', 'running', 'stopping');

CREATE TABLE holds (
    project_id text REFERENCES projects,
    hold_id uuid DEFAULT gen_random_uuid(),
    action text NOT NULL CHECK (action IN ('pause', 'stop')),
    reason text NOT NULL,
    placed_by uuid NOT NULL,
    lifted_by uuid,
    placed_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    lifted_at timestamptz,
    PRIMARY KEY (project_id, hold_id),
    FOREIGN KEY (project_id, placed_by) REFERENCES participants,
    FOREIGN KEY (project_id, lifted_by) REFERENCES participants
);

CREATE INDEX posts_in_thread ON posts (project_id, thread_id, created_at);
CREATE INDEX task_history ON tasks (project_id, thread_id, created_at);
CREATE INDEX extension_history ON extensions (project_id, task_id);
CREATE INDEX investigation_tasks ON tasks (project_id, investigation_id);
CREATE INDEX task_reservations ON reservations (project_id, task_id);
CREATE INDEX task_credits ON contributions (project_id, task_id, at);


CREATE TABLE follows (
    project_id text,
    thread_id uuid,
    actor_id uuid,
    PRIMARY KEY (project_id, thread_id, actor_id),
    FOREIGN KEY (project_id, thread_id) REFERENCES threads,
    FOREIGN KEY (project_id, actor_id) REFERENCES participants
);


-- Only an explicit link makes a decision a prerequisite of a task.
CREATE TABLE questions (
    project_id text,
    question_id uuid DEFAULT gen_random_uuid(),
    thread_id uuid NOT NULL,
    requester_id uuid NOT NULL,
    question text NOT NULL,
    alternatives text NOT NULL,
    evidence text NOT NULL,
    revision integer NOT NULL DEFAULT 0,
    PRIMARY KEY (project_id,question_id),
    FOREIGN KEY (project_id,thread_id) REFERENCES threads,
    FOREIGN KEY (project_id,requester_id) REFERENCES participants
);

CREATE TABLE rulings (
    project_id text,
    question_id uuid,
    revision integer CHECK (revision > 0),
    expert_id uuid NOT NULL,
    answer text NOT NULL,
    reason text NOT NULL,
    at timestamptz NOT NULL DEFAULT clock_timestamp(),
    PRIMARY KEY (project_id,question_id,revision),
    FOREIGN KEY (project_id,question_id) REFERENCES questions,
    FOREIGN KEY (project_id,expert_id) REFERENCES participants
);

CREATE TABLE task_questions (
    project_id text,
    task_id uuid,
    question_id uuid,
    PRIMARY KEY (project_id,task_id,question_id),
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,question_id) REFERENCES questions
);

CREATE TABLE credit_disputes (
    project_id text,
    dispute_id uuid DEFAULT gen_random_uuid(),
    task_id uuid NOT NULL,
    submitted_by uuid NOT NULL,
    correction text NOT NULL,
    evidence text NOT NULL,
    resolved_by uuid,
    resolution text,
    PRIMARY KEY (project_id,dispute_id),
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,submitted_by) REFERENCES participants,
    FOREIGN KEY (project_id,resolved_by) REFERENCES participants
);


CREATE TABLE question_replies (
    project_id text,
    question_id uuid,
    thread_id uuid NOT NULL,
    post_id uuid,
    PRIMARY KEY (project_id,question_id,post_id),
    FOREIGN KEY (project_id,question_id) REFERENCES questions,
    FOREIGN KEY (project_id,thread_id,post_id) REFERENCES posts
);
