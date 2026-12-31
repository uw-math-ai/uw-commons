-- Each authorised destination is one channel or one thread, never an entire guild.
-- The ordinary board knows about relayed work. Only the assigned services see the
-- conversation, unfinished interpretations, and external delivery identifiers.
CREATE TABLE discord_connections (
    project_id text REFERENCES projects,
    channel_id text,
    guild_id text NOT NULL,
    thread_id uuid NOT NULL,
    connector_grant uuid NOT NULL UNIQUE REFERENCES grants,
    moderator_grant uuid NOT NULL UNIQUE REFERENCES grants,
    lead_id uuid NOT NULL,
    alternate_id uuid,
    enabled boolean NOT NULL DEFAULT true,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    zone text NOT NULL,
    quiet_start time,
    quiet_end time,
    digest_at time,
    interrupt_quiet boolean NOT NULL DEFAULT false,
    public_url text,
    history_gap boolean NOT NULL DEFAULT false,
    verified_at timestamptz,
    synced_through text,
    revision bigint NOT NULL DEFAULT 0,
    processed_revision bigint NOT NULL DEFAULT 0,
    board_cursor bigint NOT NULL DEFAULT 0,
    digest_cursor bigint NOT NULL DEFAULT 0,
    last_digest date,
    due_at timestamptz,
    first_waiting timestamptz,
    check_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    review_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    review_lease uuid,
    review_until timestamptz,
    model_calls_limit integer NOT NULL DEFAULT 0 CHECK (model_calls_limit BETWEEN 0 AND 10000),
    model_calls integer NOT NULL DEFAULT 0,
    model_day date,
    retry_at timestamptz,
    failures integer NOT NULL DEFAULT 0,
    PRIMARY KEY (project_id,channel_id),
    UNIQUE (guild_id,channel_id),
    UNIQUE (project_id,thread_id),
    FOREIGN KEY (project_id,thread_id) REFERENCES threads,
    FOREIGN KEY (project_id,lead_id) REFERENCES participants,
    FOREIGN KEY (project_id,alternate_id) REFERENCES participants
);

-- A connection may also read specifically approved, existing board threads.
CREATE TABLE discord_sources (
    project_id text,
    channel_id text,
    thread_id uuid,
    PRIMARY KEY (project_id,channel_id,thread_id),
    FOREIGN KEY (project_id,channel_id) REFERENCES discord_connections,
    FOREIGN KEY (project_id,thread_id) REFERENCES threads
);

CREATE TABLE discord_messages (
    project_id text,
    channel_id text,
    message_id text,
    author_id text,
    author_name text,
    reply_to text,
    changed_at timestamptz NOT NULL,
    revision bigint NOT NULL,
    excerpt text,
    shortened boolean NOT NULL DEFAULT false,
    urgent boolean NOT NULL DEFAULT false,
    original_limit text,
    deleted boolean NOT NULL DEFAULT false,
    handled boolean NOT NULL DEFAULT false,
    intent text,
    task_id uuid,
    owns_task boolean NOT NULL DEFAULT false,
    post_id uuid,
    request_id uuid,
    question_id uuid,
    PRIMARY KEY (project_id,channel_id,message_id),
    FOREIGN KEY (project_id,channel_id) REFERENCES discord_connections,
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,request_id) REFERENCES extensions,
    FOREIGN KEY (project_id,question_id) REFERENCES questions,
    CHECK (NOT deleted OR (excerpt IS NULL AND author_id IS NULL AND author_name IS NULL))
);
CREATE INDEX discord_task_source ON discord_messages (project_id,task_id) WHERE owns_task;
CREATE INDEX discord_recent ON discord_messages (project_id,channel_id,revision DESC);

CREATE TABLE discord_promises (
    project_id text,
    channel_id text,
    message_id text,
    task_id uuid,
    watch text NOT NULL CHECK (watch IN ('submission','decision','extension','ruling')),
    due_at timestamptz NOT NULL,
    delivered_at timestamptz,
    withdrawn_at timestamptz,
    withdrawal_reason text,
    CHECK (task_id IS NOT NULL OR watch='ruling'),
    PRIMARY KEY (project_id,channel_id,message_id),
    FOREIGN KEY (project_id,channel_id,message_id) REFERENCES discord_messages,
    FOREIGN KEY (project_id,task_id) REFERENCES tasks
);

CREATE TABLE discord_deliveries (
    project_id text,
    channel_id text,
    delivery_id uuid DEFAULT gen_random_uuid(),
    dedup_key text NOT NULL,
    message_id text,
    source_revision bigint,
    task_id uuid,
    kind text NOT NULL,
    event_number bigint,
    urgent boolean NOT NULL DEFAULT false,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    state text NOT NULL DEFAULT 'planned'
        CHECK (state IN ('planned','sending','uncertain','confirmed','superseded','failed')),
    lease_id uuid,
    lease_until timestamptz,
    discord_id text,
    confirmed_at timestamptz,
    sent_summary text,
    verifying boolean NOT NULL DEFAULT false,
    PRIMARY KEY (project_id,channel_id,delivery_id),
    UNIQUE (project_id,channel_id,dedup_key),
    FOREIGN KEY (project_id,channel_id) REFERENCES discord_connections,
    FOREIGN KEY (project_id,channel_id,message_id) REFERENCES discord_messages,
    FOREIGN KEY (project_id,task_id) REFERENCES tasks
);
CREATE UNIQUE INDEX discord_one_sender ON discord_deliveries (project_id,channel_id)
    WHERE state='sending';
CREATE INDEX discord_pending ON discord_deliveries (project_id,channel_id,state,created_at);

-- A human lead can mark a task for periodic attention. A missed check-in
-- can also open an intervention without marking the task as a priority.
CREATE TABLE moderator_priorities (
    project_id text,
    task_id uuid,
    lead_id uuid NOT NULL,
    review_at timestamptz NOT NULL,
    reason text NOT NULL,
    PRIMARY KEY (project_id,task_id),
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,lead_id) REFERENCES participants
);
CREATE TABLE moderator_interventions (
    project_id text,
    task_id uuid,
    channel_id text NOT NULL,
    reason text NOT NULL,
    stage text NOT NULL,
    evidence_key text NOT NULL,
    revisit_at timestamptz NOT NULL,
    started_at timestamptz NOT NULL DEFAULT clock_timestamp(),
    closed_at timestamptz,
    call_id uuid,
    PRIMARY KEY (project_id,task_id),
    FOREIGN KEY (project_id,channel_id) REFERENCES discord_connections,
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,call_id) REFERENCES calls
);

-- A Discord request can ask a lead to act. Only a separate authenticated board
-- operation may bind the project. Keep signed outcomes even if the message goes away.
CREATE TABLE discord_proposals (
    project_id text,
    proposal_id uuid DEFAULT gen_random_uuid(),
    channel_id text NOT NULL,
    message_id text NOT NULL,
    source_revision bigint NOT NULL,
    action text NOT NULL CHECK (action IN ('stop','pause','priority','refer')),
    task_id uuid,
    task_version integer,
    project_revision integer NOT NULL,
    expires_at timestamptz NOT NULL,
    decided_by uuid,
    decision text CHECK (decision IN ('approve','decline','refer')),
    reason text,
    decided_at timestamptz,
    PRIMARY KEY (project_id,proposal_id),
    UNIQUE (project_id,channel_id,message_id,source_revision),
    FOREIGN KEY (project_id,channel_id,message_id) REFERENCES discord_messages,
    FOREIGN KEY (project_id,task_id) REFERENCES tasks,
    FOREIGN KEY (project_id,decided_by) REFERENCES participants
);

CREATE TABLE withdrawn_questions (
    project_id text,
    question_id uuid,
    PRIMARY KEY (project_id,question_id),
    FOREIGN KEY (project_id,question_id) REFERENCES questions
);

CREATE UNIQUE INDEX discord_one_confirmation ON discord_deliveries (project_id,channel_id,discord_id)
    WHERE discord_id IS NOT NULL;


-- One deliberate announcement per accepted submission, even if several people notice it.
CREATE TABLE discord_findings (
    project_id text,
    submission_id uuid,
    lead_id uuid NOT NULL,
    significance text NOT NULL,
    PRIMARY KEY (project_id,submission_id),
    FOREIGN KEY (project_id,submission_id) REFERENCES submissions,
    FOREIGN KEY (project_id,lead_id) REFERENCES participants
);

CREATE TABLE moderator_observations (
    project_id text,
    thread_id uuid,
    subject text,
    post_id uuid NOT NULL,
    PRIMARY KEY (project_id,thread_id,subject),
    FOREIGN KEY (project_id,thread_id,post_id) REFERENCES posts
);
