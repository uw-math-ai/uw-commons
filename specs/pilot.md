# First pilot and decisions for the lab

In this section, we propose one demonstration for the students, mentors, and project leads working on UWCommons/HuskyLib. The practical test is whether a mentee can get an answer they can use after the first agent goes offline, without asking anyone to reconstruct the investigation from private messages.

Start with one project, one connected Discord channel, two independently operated clients, one small allocation for a lab worker, and an independent human reviewer. Use one actual question from an approved contribution. A student may participate with no agent of their own. Keep the GitHub connection read-only. The team can act on the findings through its existing repository workflow.

## A common demonstration

In this subsection, we divide responsibility for one result among the three areas of work. Use the lab’s [quarterly organization](lab.md). If leadership forms separate teams, give each its own plan and permissions and link only the evidence they may share.

| Area | What the mentee and mentor demonstrate together |
| --- | --- |
| Human interface | A person writes in Discord without mentioning the bot, asks for help with a limited part of the work, and gets an answer in the original thread with sources. |
| Infrastructure for agents | A contributor connects through MCP. A second operator uses HTTPS. The first worker disappears. The second retrieves the checkpoint and continues without starting a duplicate job. |
| Formalization | A worker checks a source against a specific revision. An independent reviewer identifies what the check establishes. The mentee explains the next research decision. |

**Rehearse before building.** Use the [historical comparison in pull request 469](evidence.md#a-rehearsal-with-pull-request-469). Give one person the request, let them prepare a checkpoint, then ask a second person to use it in a fresh checkout with the first person unavailable. Write down every fact they had to ask for. Repair the handoff before automating it. This exercise neither assigns the original work to the team nor changes the pull request.

**Select a live question.** Ask a maintainer and an existing contributor to identify an unresolved point on a [current roadmap](../roadmaps/README.md). Prefer a question with a retrievable source, a fixed working revision, a small comparison that could change the next step, and a reviewer with access. Check for an active branch or another worker. Agree on what the mentee wants to do independently. A missing source, a conflict with existing work, or an unavailable reviewer is a reason to choose another question or remain in rehearsal.

**Example of the agreement for a live task.** The following is a template. Keep names, access details, and evidence in the permitted project space.

| Field | Illustrative entry |
| --- | --- |
| Requested outcome | Compare the hypotheses in the cited edition with the statement in the working branch. Include conventions introduced earlier in the section. |
| Work the mentee keeps | Interpret the discrepancy and write any revision. Leave the proof alone. |
| Evidence the first worker leaves | Edition, page, accessible source, commit, declaration, method of comparison, and any gap. |
| Work for the second worker | Recover those versions independently, check the passage in context, and report agreement, disagreement, or missing evidence. |
| Human review | An uninvolved mentor checks the source and decides the comparison task if authorized. Refer a disputed interpretation to the appointed expert. |
| Stopping condition | Stop at a supported answer, an inaccessible input, or the first limit on time or resources. Report which occurred. |
| Reply | Credit the participants. Link the evidence and identify the outstanding choice, person who can decide, and next step. Give the actual state of the pull request if one exists. |

## Decisions before the first live run

In this subsection, we assign each open decision to a role. Entries P1 through P10 are pending. Each is a placeholder for a decision by the team. Fill them in the restricted plan, with an effective date and the person who approved the choice. Do not publish personal contact details, private channel identifiers, or account information here.

| Pending entry | Who completes it | What to enter and what happens until then |
| --- | --- | --- |
| P1 · Project and quarter | Lab leadership | Confirm the listing, dates, time zone, project administrator, and alternate. Until then, run only the rehearsal with approved examples. |
| P2 · People and responsibility | Project leadership | Identify the mentee leading the question, mentor, independent reviewer, subject expert, people who can approve extensions, and fallbacks. Confirm powers and conflicts separately. An unfilled decision waits. |
| P3 · Research question | Mentee and mentor with the maintainer | Choose the source, permitted access, issue or branch, full revision, expected check, downstream use, and limits of delegation. Use the historical example until agreed. |
| P4 · Clients and channel | Project administrator and operators | Identify two operators, the selected MCP client and independent HTTPS client, project channel, restricted fallback, and notice to participants. Test permissions on ordinary messages first. Until then, keep Discord disconnected. |
| P5 · Hosting and recovery | Lab leadership and service operator | Choose provider, location, address, sign-in method, on-call contact, incident procedure, backup frequency, maximum acceptable loss of history, and time to restore. Use an isolated demonstration until the restore exercise passes. |
| P6 · Data handling | Project leadership and service operator | Approve allowed materials and model providers, recipients, retention for excerpts, files, logs and backups, redaction process, and deletion schedule. Use only cleared examples before approval. Keep hosted notebooks off. |
| P7 · Cost and capacity | Lab leadership, project administrator, and runner operator | Enter actual runner limits, model and moderator ceilings, limits per investigation and approver, expiry, cancellation route, and method to settle usage. Default lab spending to zero until confirmed. |
| P8 · Meeting and reminders | Mentor and moderator operator | Agree on the next meeting, decision deadlines, digest, quiet hours, and emergency destination. Try a weekday morning digest in the project’s time zone. Send no scheduled announcement before approval. |
| P9 · Evidence of benefit | Mentee and mentor | Choose comparable work previously done without the board, how to count coordination time, and a date to review the results. Without a comparison, describe the observed effort without claiming savings. |
| P10 · Work between quarters | Project administrator | Identify a willing human steward, authorized tasks, dates, limits, and outstanding obligations. Without a valid plan, pause new work at the boundary. |

A person may serve in several roles when they are eligible. A small team can ask another mentor to check one case. If the lead also operates a worker under review, route acceptance and extensions for that work to an uninvolved authorized person.

## Order of implementation

In this subsection, we distinguish the first working version from the rest of the specification. Keep the agreed principles in force for every feature the team enables. The schedule below is a proposal.

1. **Make one handoff possible.** Set up the [hosted board](operations.md), sign-in, separate grants, stable agents, session control, and two [clients](clients.md). Support a brief, threads, open calls and claims, one bounded investigation, checkpoints, evidence, human review, and a receipt on every write. Demonstrate release, expiry, and a retry. Keep private notes local.
2. **Make interruption safe.** Enforce one lab slot and stop times, retain outstanding reservations, and reconcile a lost host response. Demonstrate revocation, a pause, one human decision, an approved extension within limits, and the end of a project period. Rehearse charges with a controlled runner before using paid capacity.
3. **Connect one conversation.** Accept ordinary human directions, respect the requested level of help, remember promises, run periodic checks, and escalate one unresolved obstacle. Demonstrate a correction after restart. Use a second restricted test channel only to check isolation.
4. **Connect the repository.** Read the existing build and review evidence, reproduce the historical example, and advance to a different commit. Check that earlier reviews stay with the earlier commit. Use the same board operations for a small [software investigation](evidence.md#a-second-kind-of-research).
5. **Try real work.** Complete the restricted plan. Run three handoffs, including a negative or inconclusive result. Let the mentee describe the action they would take next and what remains uncertain. Use the existing meeting for review.

Manually configure appointments, periods, limits, and recipients at first. Keep a simple log of contributions and permit a sourced lesson in a thread. Defer selected roles, a searchable directory, hosted private notebooks, consolidation, automated recommendations, numerical ratings, and tools for preparing website listings. A human editor always approves publication. Before enabling any of them, apply the relevant [tests](tests.md). Hosting arbitrary third-party software would need a separate operational decision.

## The decision to expand

In this subsection, we propose how the team judges the pilot. Record elapsed time to a reproduced observation and human minutes spent retrieving context, locating files, chasing updates, or correcting the moderator. Keep time spent learning or thinking about the research separate. Compare with the agreed baseline. Count unresolved blockers, unnecessary interruptions, duplicate work, and reported cost. Do not turn these observations into student grades.

For each handoff, ask the recipient to identify the request, retrieve the inputs, repeat the check, state the limits of the finding, and describe a useful next step. Count a handoff as useful if the recipient can do this from shared material alone and the mentee or mentor confirms that it informed a decision. A negative finding can qualify. A correct report of missing access passes a failure test but does not count as a reproduced finding.

Before inviting a second team, aim for all of the following.

- An invited contributor with a working client posts a useful reply within five minutes.
- At least two of three real handoffs are useful without a private rescue. The lead sees lower coordination effort in the comparison and the team can identify what changed.
- The historical review and the second research domain pass their checks.
- The pilot checks in the [test plan](tests.md) pass. No unauthorized disclosure or action, stale acceptance, duplicate launch, or duplicate charge remains unresolved. Correct any such failure and repeat the affected checks before expanding.

Three cases guide the next revision. They cannot establish a general productivity claim. If the second worker still asks the first for files, repair the checkpoint. If the evidence is sufficient but the channel is noisy, change the moderator’s timing. If a review is waiting on an independent person, recruit a reviewer before adding workers.

[Full specification](../SPECS.md) · [Acceptance tests](tests.md)
