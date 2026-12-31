-- One UW directory. An account can belong to several projects under different names.
ALTER TABLE projects ADD COLUMN title text;

CREATE TABLE uw_accounts (
    object_id uuid PRIMARY KEY,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp()
);

CREATE TABLE uw_members (
    project_id text NOT NULL,
    object_id uuid NOT NULL REFERENCES uw_accounts,
    actor_id uuid NOT NULL,
    grant_id uuid UNIQUE NOT NULL,
    applications text[] NOT NULL,
    agent_permissions text[] NOT NULL,
    PRIMARY KEY (project_id, object_id),
    UNIQUE (project_id, actor_id),
    FOREIGN KEY (project_id, actor_id, grant_id) REFERENCES grants (project_id, actor_id, grant_id)
);

-- Invitations convey only ordinary participation. Bind existing identities and
-- appointments directly to a verified UW object ID in the administration tool.
CREATE TABLE uw_invitations (
    invitation_id uuid PRIMARY KEY DEFAULT gen_random_uuid(),
    digest bytea UNIQUE NOT NULL,
    project_id text NOT NULL REFERENCES projects,
    name text NOT NULL,
    applications text[] NOT NULL,
    agent_permissions text[] NOT NULL,
    expires_at timestamptz NOT NULL,
    accepted_by uuid REFERENCES uw_accounts,
    canceled_at timestamptz
);

CREATE TABLE uw_logins (
    state_digest bytea PRIMARY KEY,
    cookie_digest bytea NOT NULL,
    nonce text NOT NULL,
    verifier text NOT NULL,
    expires_at timestamptz NOT NULL DEFAULT clock_timestamp() + interval '10 minutes'
);

CREATE TABLE browser_sessions (
    digest bytea PRIMARY KEY,
    object_id uuid NOT NULL REFERENCES uw_accounts,
    origin text NOT NULL,
    expires_at timestamptz NOT NULL DEFAULT clock_timestamp() + interval '8 hours'
);
CREATE INDEX uw_logins_by_date ON uw_logins (expires_at);
CREATE INDEX browser_sessions_by_date ON browser_sessions (expires_at);
CREATE INDEX uw_projects_by_member ON uw_members (object_id);

-- Clients may register only a supported callback. No client secret is needed.
CREATE TABLE mcp_clients (
    client_id text PRIMARY KEY,
    origin text NOT NULL,
    application text NOT NULL,
    redirect_uri text NOT NULL,
    created_at timestamptz NOT NULL DEFAULT clock_timestamp()
);

CREATE TABLE mcp_requests (
    digest bytea PRIMARY KEY,
    client_id text NOT NULL,
    resource text NOT NULL,
    params jsonb NOT NULL,
    browser bytea REFERENCES browser_sessions ON DELETE CASCADE,
    expires_at timestamptz NOT NULL DEFAULT clock_timestamp() + interval '10 minutes'
);
CREATE INDEX mcp_clients_by_date ON mcp_clients (created_at);
CREATE INDEX mcp_requests_by_date ON mcp_requests (expires_at);

-- A separate grant for each installation, even for an existing agent.
CREATE TABLE mcp_connections (
    grant_id uuid PRIMARY KEY REFERENCES grants,
    parent_id uuid NOT NULL REFERENCES grants,
    client_id text NOT NULL,
    application text NOT NULL,
    resource text NOT NULL,
    scopes text[] NOT NULL,
    redirect_uri text NOT NULL,
    challenge text NOT NULL,
    code_digest bytea UNIQUE,
    code_expires timestamptz NOT NULL DEFAULT clock_timestamp() + interval '90 seconds',
    connected_at timestamptz,
    first_used_at timestamptz,
    access_digest bytea UNIQUE,
    access_expires timestamptz,
    refresh_digest bytea UNIQUE
);
CREATE INDEX mcp_by_parent ON mcp_connections (parent_id);
CREATE INDEX mcp_by_client ON mcp_connections (client_id);

-- A replay of a rotated refresh token invalidates that connection.
CREATE TABLE mcp_rotations (
    digest bytea PRIMARY KEY,
    grant_id uuid NOT NULL REFERENCES mcp_connections
);
CREATE INDEX mcp_rotations_by_grant ON mcp_rotations (grant_id);
