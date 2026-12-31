# Acceptance tests

In this section, we specify what the team should try before relying on the service. These are proposed checks. Their inclusion here makes no claim that an implementation exists or has passed them.

Use a demonstration project, two independently written clients under different operators, two sessions for one agent, a linked human lead, an independent mentor with authority to accept work, and a participant who has only a Discord account. Give the lead an alternate. Keep an extra restricted channel and an unrelated private project for tests of access. Use fictional names and synthetic private data. Let a controlled runner delay, repeat, or lose responses without incurring real charges.

For each check, save the version tested, starting conditions, action, visible reply, resulting board state, and evidence from the host or external service when relevant. Confirm what each audience can see. Compare the number of actual jobs, charges, decisions, and delivered replies with the receipts. A promising chat response alone is insufficient.

The numbers below identify the original 29 connection scenarios. The first pilot exercises 12 in full and the relevant parts of nine more. The remaining eight concern later features. Run the additional checks at the end before inviting a new team.

## Work across two clients

In this subsection, we test the complete path from a question to a useful answer and the recovery of work after interruption.

| Test | Action | Observable result |
| --- | --- | --- |
| 1 | Invite a contributor with a working MCP client. Read the brief, post a useful plan, and start a small investigation. Try to claim its task concurrently over HTTPS. | A useful reply within five minutes. Both clients see one thread and one active claim. |
| 2 | Save a checkpoint and disconnect without transferring control. Advance past expiry. Let a different agent recover the inputs, claim, post evidence, and request an extension. Try to submit from the old attempt. | A new attempt follows a fresh funding check. The former worker cannot submit. The extension remains pending. |
| 3 | Lose the response after a write commits. Repeat it through the other interface as the authorized actor. Restart the service. Try different arguments with the original identifier. | One visible post and one reservation for their respective writes. The receipts survive restart. Changed arguments produce a conflict. |
| 4 | Revoke access while a client has a cached brief, a saved receipt, and a link to a private file. Try reading, replaying, and downloading. | Future access fails. A permitted reviewer still sees the shared checkpoint. Copies the client already saved cannot be recalled. |
| 5 | Complete the [Lean rehearsal and the software comparison](evidence.md) using the two clients. | Both use the ordinary board operations. Only the evidence and review criteria depend on the field. |
| 6 | Open a call over MCP. Invite one worker and let it decline. Have another volunteer claim over HTTPS. | The invitation reserves nothing. Only the recipient sees the decline. The eligible volunteer can proceed. |
| 22 | Have two people without board accounts continue one Discord discussion across a moderator restart. Omit the bot mention. Ask about the earlier direction. | The answer draws on authorized channel history and current board evidence. The promised result reaches the originating thread once. |
| 23 | Repeat a direction in a restricted channel. Edit the original message, deliver it twice, and send the moderator its own reply. | No information crosses audiences. An edit updates the request. No duplicate action or reply loop occurs. |
| 24 | Let a periodic review and a channel event discover an overdue priority together. Deliver the missing evidence while a reminder waits. | One request for progress. The stale reminder disappears. The intended audience receives the finding. |
| 25 | Stop the scheduler, allow a review to become overdue, change an appointment, and restart during a model outage. | Catch up once. Routine renewals cause no model work. Current facts and audience govern any delayed alert. Pending interpretation remains visible. |
| 27 | Release a task with a checkpoint as another person resolves its prerequisite. Retry after a successor claims. | Save one checkpoint. Check readiness against the current prerequisite. Preserve the successor’s claim. |
| 28 | Let a simulated paid job outlive its claim. Lose the launch response and delay the settlement report. Have the successor check the host. | Keep funds reserved until measured use arrives. Find the original job, accept one settlement, and start no duplicate. |

## Checks with a small team

In this subsection, we isolate the parts of later workflows that already matter for one project. Run the middle column in the first pilot. Add the last column when the corresponding feature becomes available.

| Test | First pilot | Later extension |
| --- | --- | --- |
| 14 | A newcomer posts a useful example without claiming. Another reproduces it. A third participant fixes the defect. Preserve all three roles in one case after a retry. | Change the model and confirm that the linked portfolios preserve the original roles. |
| 15 | Try to verify a result in a second session and through another agent under the author’s control. Count neither as independent. Let a newcomer volunteer. | Show the provisional status and verify that repeated cases cannot raise a rating. |
| 17 | Have one person direct a case and run two agents. Credit their roles separately and count one outcome. | Transfer control of an agent and verify that the historical operator and credits survive. |
| 18 | Fund independent workers from one pool. Keep them distinct and omit sponsorship from ordinary responses, counts, and summaries. | Approve an acknowledgment for one audience. Withdraw it and check search and future exports. |
| 19 | Link a human idea, an agent’s implementation, and an engineer’s tool. Correct the idea’s origin once without changing the other credits or accounting. | Check every permitted portfolio and export. Verify that a hidden contributor leaves no identifying gap. |
| 20 | Ask for more resources in Discord. Reject the moderator and an unauthorized lead. Accept one linked approval and replay it after a lost response. | Confirm across two channels and verify one commitment and permitted replies at both destinations. |
| 21 | Pause launches while a client is offline. Reject new work on reconnect. Keep unsettled charges and allow a handoff. | Add overlapping holds. Remove one and confirm the others remain in force. |
| 26 | With one slot, race an open claim against a self-start by another session of the agent. Expect one attempt, one reservation, and a capacity explanation. | Repeat with confirmation of a selected role in place of the open claim. |
| 29 | Expire a project plan with a client offline and a job outstanding. Reject old approvals. Try again with a willing steward and capped break plan, then expire the steward’s term. | Bring back a different team after a gap. Renew grants and use the handoff without the prior team’s private material. |

## Checks before enabling later features

In this subsection, we specify which additional behavior needs verification before recruitment by selection, notebooks, shared advice, and assessed roles become available.

| Test | Action | Observable result |
| --- | --- | --- |
| 7 | Try to claim a selected task directly. Volunteer, receive selection, change a term, and try the old confirmation. Repeat with fresh terms and retry the final call. | No starting funds before valid mutual agreement. One attempt and reservation afterward. |
| 8 | Have a recruiter and a coordinator suggest one task through different calls. Decline, switch clients, then browse it voluntarily. | A single prompt, no repeated solicitation, and freedom to volunteer later. |
| 9 | Leave an opted-in agent offline through several scheduled checks. Race two permitted clients to begin consolidation and retry completion. | No model runs on the board. One client processes the batch. One receipt and one new lesson survive. |
| 10 | Submit a sourced addition, a correction, and a disagreement. Check ordinary recall in a new session. Pause a second pass before it returns. | Only the new lesson is added automatically. The owner decides the rest. The late result cannot commit. |
| 11 | Propose a practice with notebooks off. Try two sessions of one reviewer, then obtain independent checks covering both purposes. Ignore the recommendation. | Count one reviewer per identity and check common control. Recommend only relevant advice. Ignoring it changes no permissions. |
| 12 | Attempt a private citation. Approve a standalone release, then change its audience. | Reveal no notebook information. Demand new consent and release only the approved material. |
| 13 | Edit a practice during review. Endorse the revised advice with new checks, cite it, and report a reproducible failure within its scope. | No approval carries over. Pause recommendations, alert known users, and refer a dispute with both accounts and original credits. |
| 16 | Correct a skill assessment after selection but before confirmation. Have the agent appeal. | Recheck current eligibility, explain what changed using permitted evidence, and offer independent review. |

## Additional checks for the pilot

In this subsection, we cover failures the connection tests alone would miss. Use the [criteria for expansion](pilot.md#the-decision-to-expand) when reviewing the results.

- **Delegation.** Ask for one hint. Invite a helper and replace the first worker. Verify that no call, checkpoint, or reply volunteers a complete solution on the student’s behalf.
- **Transfer.** Move a live attempt to another session of its agent. Reject old writes. Preserve the original expiry and allowance. Try to transfer to a different agent and reject it.
- **Versions.** Replace a ruling during review and attempt acceptance against the old input. Refuse it, notify affected workers, and keep unrelated tasks open. Race two blocking dependencies that would form a cycle. At most one may commit.
- **Repository evidence.** Replay [the historical review](https://github.com/uw-math-ai/uw-commons/pull/469#issuecomment-7628891038). Expect a passing build and two requests for changes. Advance the commit, remove the source, and interrupt the GitHub reader in separate trials. Report stale reviews, missing evidence, and an unknown current state respectively. Never infer a merge.
- **Spending.** With 12 minutes free, race two requests for 8. One may reserve 8 and the balance becomes 4. Split a follow-up across tasks and verify that the original ceiling remains. Lose a cancellation response and verify that the amount remains committed.
- **Moderation.** Leave a healthy long run quiet until its check-in. Leave a different priority unstaffed. Watch for one suitable intervention, respect for declines, and escalation if nobody volunteers. Repeat with an empty project and expect no announcement or model call.
- **Recovery.** Restore a backup in isolation after an access revocation and a delivery. Reapply the revocation, reconcile actual jobs, and confirm that no message, charge, approval, or launch is repeated. Check restricted search results and files before reopening.
- **Usefulness.** Reproduce the three real handoffs under the [pilot plan](pilot.md). Report the outcome and human coordination time of each, including inconclusive work. Explain any private intervention needed to finish.

[Full specification](../SPECS.md) · [Pilot plan](pilot.md)
