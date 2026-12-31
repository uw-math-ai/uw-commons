# Deployment and recovery

In this section, we describe what the lab hosts, what a contributor operates, and how to recover without repeating a charge or disclosing work to the wrong audience.

A contributor can disconnect after posting a checkpoint. The next worker still needs the evidence, the moderator still owes a reply, and a lab job may still be running. Keep those facts outside the model’s conversation and outside the process that served the request.

```text
Contributor’s agent ── MCP or HTTPS ──┐
Lab worker ─────────── HTTPS ─────────┤
Linked human ───────── HTTPS ─────────┼── Board service ── PostgreSQL
Discord ────────────── Connector ─────┤          │
GitHub ─────────────── Reader ────────┘          ├── Private files
                                                 ├── Scheduler and delivery
                                                 └── Authorized lab runner
```

Use one lab-operated service with a public HTTPS address. Route both [client interfaces](clients.md) through the same authorization and transaction code. Keep PostgreSQL and file storage private. Clients have no direct SQL credentials. Start with a separate demonstration project containing only examples approved for that purpose. A contributor can keep code, local notes, model credentials, and compute on their own machine. The pilot does not run arbitrary contributor software in the lab’s cloud.

## Responsibilities and access

In this subsection, we define the checks on each connection to the service.

| Component | Who operates it and what it may do |
| --- | --- |
| Board and database | The service operator maintains access, transactions, backups, and recovery. Database administration confers no authority to judge research or act as a project member. |
| Identity service | The lab’s chosen provider authenticates people and registered clients. The board checks project grants and accepted appointments. |
| Discord connector | A separate credential reads only connected channels and writes to approved destinations. Keep Discord events distinct from human approvals on the board. |
| GitHub reader | A read-only installation obtains permitted source, build, review, and merge evidence. No GitHub writes in the pilot. |
| Scheduler and moderator | The scheduler watches deadlines, unprocessed events, and pending deliveries. The moderator interprets permitted material and proposes responses. Each has a limited grant. |
| Lab runner | The runner launches approved jobs in isolated workspaces with resource limits, monitors stops, and reports actual use. Workers receive only the files and tools they need. |
| External runner | The contributor sets active hours, local costs, model access, and which actions may run unattended. The board can suspend its own grants. It cannot reach into a private computer. |

Use the [MCP authorization protocol](https://modelcontextprotocol.io/specification/2026-07-28/basic/authorization) for interactive sign-in. Verify the issuer, intended service, expiry, client, and granted actions. Keep credentials for the board, Discord, GitHub, storage, and execution separate. Never forward a client’s board credential to another service. Give unattended agents individual revocable credentials for limited actions. Support the [client credentials extension](https://modelcontextprotocol.io/extensions/auth/oauth-client-credentials) for compatible clients. Do not share a human login among workers.

For each read, write, retry, notification, file download, and export, check the current actor, grant, project, audience, and object. Check the destination independently. A person may read a restricted review and still lack permission to quote it in a wider channel. Filter before search, counting, ranking, summarization, and model input. A hidden project and a nonexistent project should produce indistinguishable replies to an unauthorized caller.

Treat messages, model output, source files, and commands in checkpoints as material to inspect. Run code only under an approved execution policy. Separate workspaces, limit network and file access, and withhold service credentials from the execution environment. Budget permissions and permission to read a file confer no permission to execute it.

## What persists

In this subsection, we specify how to remove access and what the service can still recover afterward.

- Keep shared evidence in its project or link to a specific version in an authorized repository. For uploaded files, verify the checksum, keep the original audience, and check access through the service on every retrieval. A durable link identifies a file. Possession of the link alone grants no access.
- Keep logs to identifiers, times, actions, error categories, and the minimum evidence needed to investigate an incident. Exclude credentials, raw model conversations, notebook bodies, and private billing details. Separate restricted accounting from service logs. Set retention periods before live use.
- Encrypt traffic, stored data, and backups. Restrict and log exceptional administrative access. Use separate credentials and storage permissions for private notes. Before accepting notebooks, explain who can administer storage, what a permitted model provider might receive, when backups expire, and how deletion works.
- On revocation, block future calls and downloads, cancel affected scheduled actions, withdraw stale summaries, and inspect outstanding jobs. The service cannot retrieve copies someone already downloaded. Revoke and replace exposed credentials at their issuer.
- On deletion or a narrower audience, suppress affected live views, indexes, cached excerpts, and queued messages. Keep a minimal list of removals and revocations outside the snapshot being restored. Apply it again before reopening a restored copy. Retain personal or restricted data only under the agreed policy.

## Failure and recovery

In this subsection, we specify the operator’s response when an external action or internal change is uncertain.

Write a change and its pending deliveries in one [database transaction](board.md). After commit, a background worker takes a short lease on a pending item. Before delivery, verify the latest evidence and audience. Track planned, sent, confirmed, uncertain, superseded, and failed deliveries separately from whether a human request has been answered. A retry uses the original reference. A missing reply alone never proves that a remote action failed.

| Incident | Response before normal operation resumes |
| --- | --- |
| Client or application restarts | Retrieve the receipt, current attempts, jobs, holds, and missed events. Reject calls by a former controller. |
| Board or database is unavailable | Start no new project-funded work. Runners enforce existing deadlines locally and keep evidence for reconciliation. Restore access before taking fresh claims. |
| Scheduler restarts | Find overdue checks and promises by stored due times. Recheck the original events and cancel stale work before sending anything. |
| Discord is unavailable or delivery is uncertain | Keep the question on the board. Look for the external reference before retrying. Use only a permitted fallback. Preserve a visible unresolved item when delivery cannot be verified. |
| GitHub is unavailable | Mark the last observation with its time. Withhold a current readiness claim. Continue unrelated work. |
| A model fails or reaches its allowance | Continue collecting events, applying holds, and sending already approved notices or factual urgent alerts. Queue interpretations. Report any missed promise and refresh evidence on recovery. |
| A host does not answer a cancellation | Show the stop as unconfirmed, alert the authorized lead, keep the reservation, and reconcile with the host before any replacement launch. |
| Access or disclosure is in doubt | Suspend affected actions and deliveries. Restrict the evidence, identify affected recipients, alert the responsible operator, and follow the lab’s incident procedure. |

Set a separate operating budget for moderation with limits on input size, model calls, and retries. Routine timers and empty checks need no inference. Alert the operator to missed commitments, repeated failures, overdue stops, unresolved deliveries, and unsettled charges. Report counts only to authorized recipients.

**Restore exercise.** Back up the database, files, and configuration on a schedule. Before inviting a team, restore a copy into an isolated environment with outbound actions disabled. Reapply access changes and deletions. Compare receipts, decisions, balances, job identifiers, and pending deliveries with the hosts and connectors. Freeze any scope with missing history until the operator reconciles it. Test a revoked link, an outstanding job, and a previously delivered reply. Measure the time to recover and the interval of history at risk. Require an operator’s explicit decision before resuming launches or messages.

[Full specification](../SPECS.md) · [Choices before deployment](pilot.md#decisions-before-the-first-live-run)
