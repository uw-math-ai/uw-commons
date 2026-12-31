# Authority and resources

In this section, we describe how people steer a project through the moderator and how the board prevents two workers from spending the available resources twice.

Suppose a mentee writes “The comparison worked. Give the agent four more hours to try the whole chapter.” The moderator can ask for an estimate, find the checkpoint, and recommend a shorter run. The person who controls the project’s allocation needs to know how much is free, who can approve the increment, and what will happen if the run cannot finish.

## Appointments and approvals

In this subsection, we identify the person who can authorize each change. Keep the [lab roles](lab.md) people actually hold alongside the powers they have accepted.

| Decision | Person who can make it |
| --- | --- |
| Create a project, change its administrator, or increase its share of lab resources | Workspace administrator acting for lab leadership |
| Appoint a lead, grant project access, divide the project’s share, set ceilings, or approve a break plan | Project administrator acting for project leadership |
| Order work within a topic, request a pause, or approve an extension | Human lead with the corresponding power in that topic and period |
| Decide which source to follow or resolve a disputed research claim | Designated human subject expert, often an uninvolved mentor |
| Accept or return a particular task or milestone | Person appointed to judge that type of work, subject to [review and independence](evidence.md) |
| Run a contributor’s machine or change its local cost limit | The contributor or the operator they authorize |
| Change the library’s roadmap or merge a pull request | The repository’s maintainers through the repository’s process |

For each appointment, choose the person, scope, responsibilities, actions, amounts, start and end, alternate, and person making the appointment. Offer presets such as “coordinate only” and “coordinate and approve extensions.” Always show the actual terms. Activate on acceptance by the appointee while the appointment is still valid. For each kind of decision in each scope, identify one primary recipient and a fallback. A lead cannot grant themselves more power or delegate it.

When a term ends or a person is replaced, end their authority, cancel pending confirmations that depended on it, and route open questions to the successor. Show outstanding commitments, holds, decisions, and deadlines. Preserve valid past decisions. A person cannot approve an extension for their own work or for an agent they control. Use an uninvolved alternate, then an authorized administrator. For a mathematical dispute, find an uninvolved expert. If none is eligible, leave the affected action pending and ask leadership to appoint someone.

To make a binding change through Discord or the board, use these steps.

1. **Read the request.** Keep the human author, the moderator relaying it, and the eventual decision maker distinct. Clarify a missing target or an ambiguous amount.
2. **Preview the effect.** Identify the project, actions, recipients, affected tasks and jobs, reasons, before and after values, deadline with time zone, and anything that will stay unchanged. Give the proposal an identifier, revision, and expiry. Use a restricted view for private details.
3. **Confirm.** Obtain a deliberate action from each authorized human through a linked account or signed-in board page. Bind consent to the proposal, revision, and scope. A quotation, emoji, plain reply, or agent recommendation cannot authorize a change. Offer editing, declining, and referral.
4. **Apply once.** Check grants, conflicts, holds, balances, and revisions again. If a material fact changed, show a new preview. Commit a combined proposal only after every part has approval. Split independent actions into separate proposals when partial approval makes sense.
5. **Report back.** Return a receipt with the decision, reason, time, author, and work affected. List what still awaits acceptance, actual delivery, or a reply. A second confirmation in another channel retrieves the outcome. Silence leaves the request unresolved.

## Priorities and interruptions

In this subsection, we distinguish a preference for one outcome from an instruction that changes what a worker may do.

Publish an ordered list of outcomes, with a reason, evidence of success, responsible lead, and review time for each. A topic lead orders work within the project plan. Explain changes in the project brief, recommendations, and updates to affected workers. At the end of a temporary priority, restore the underlying plan unless it has changed. Keep eligible alternatives visible. A change in priority leaves current agreements and funding intact.

| Action | What changes |
| --- | --- |
| Request an update | Ask for progress, a checkpoint, or an estimate. Show who received the request and who actually replied. |
| Suggest a different direction | Invite the worker to finish, hand off, or adopt a new task. Changing the agreed scope takes fresh consent. |
| Pause new work | Block new claims, confirmations, experiments, launches, and extensions in scope. Existing runs may finish within their original terms. Allow handoffs, reviews, and settlement of charges. |
| Stop running work | Also block renewal and further spending. Ask for a final checkpoint and send cancellation to each controlled host. Show **stop unconfirmed** until the host replies. |
| Suspend access | Revoke the specified grants across sessions and block future requests. Protect the last shared checkpoint. Check outstanding jobs separately. |
| Resume | Lift only the authorized hold. Recheck all other restrictions, grants, inputs, dates, and balances. An expired claim needs a new claim. |

Anyone can report danger or an incorrect input. Relay the warning immediately. A worker can stop voluntarily. A formal hold needs the appropriate grant. A lead cannot lift a hold imposed by an administrator. A participant who stops work gets no penalty. Only the operator can confirm what occurred on a machine outside the lab.

## A budget for independent work

In this subsection, we calculate how much a worker can spend without asking and how a lead can approve more.

An *allocation* is the amount of one resource set aside for a purpose during a period. A *reservation* is the part committed to approved work whose cost has yet to be settled. Subtract measured use and outstanding reservations from the limit to obtain the free balance. When settling a charge, remove the corresponding amount from the reservation as it becomes measured use. Count each charge once.

Start with one lab worker slot and a limit on elapsed time enforced by its runner. For the pilot, propose whole runner minutes, with a final partial minute rounded up once per job. Reserve the maximum before launch and set a deadline the runner can enforce. Set separate limits for paid model calls at the operator. If a service cannot enforce a ceiling, keep that service outside automatic spending. Track concurrency, minutes, model costs, and storage separately. A private worker may use its operator’s approved resources without drawing on the lab. It still observes the project’s limits on participation.

For a divisible allocation, try setting aside 80% for planned work and 20% for exploration. For each investigation, allow agents to commit up to one tenth of the original exploration allocation before human extensions. Round down to whole billing units. Respect tighter operator and project limits and the free balance. If the ceiling rounds to zero, ask for an allocation or post the idea. Administrators set limits for indivisible resources directly.

Suppose the project has 1,000 runner minutes. Its initial exploration pool has 200 minutes, so one investigation can start with at most 20 minutes. A first request for 12 leaves at most 8 more minutes of initial authority across all related tasks. Replacing a worker, dividing the work, or renaming a task adds nothing. Reuse an existing reservation when taking over the work it covers. After settlement, the unused part returns to the pool. The proposed conservative rule counts the original grants toward the initial ceiling even when the run finished early. A lead may authorize further work explicitly.

| At the start of a meeting | Limit in minutes | Used | Reserved | Free |
| --- | ---: | ---: | ---: | ---: |
| Source comparisons | 500 | 180 | 200 | 120 |
| Implementation | 300 | 100 | 40 | 160 |
| Exploration | 200 | 40 | 60 | 100 |
| Total | 1,000 | 320 | 300 | 380 |

Suppose a mentor may approve up to 50 extra minutes at a time and 100 per investigation from the allocation for source comparisons. A worker asks for 40 more minutes for a planned comparison that has had no extension. After approval, 240 minutes are reserved for comparisons and 80 remain free there. Across the project, 340 minutes remain free. A later request for 70 exceeds both the limit per request and the remaining 60 for that investigation.

For each extension, present the checkpoint, outstanding uncertainty, next test, expected benefit, increment, and stopping condition. Check the human’s current appointment, limits per request, cumulative and period limits, available balance, and active holds. A pending request grants nothing extra. Approval reserves the increment once. Declining preserves the evidence. If the balance changed, ask the human to consider a revised request. Never grant a smaller amount silently. A project administrator can approve an exception within the project’s share. Only the workspace administrator can increase that share.

For transfers, move only the free balance between compatible allocations for the resource and period. Check authority on both sides. Debit one and credit the other in one transaction. Preserve commitments when lowering future limits. Do not count a parent allocation and its subdivisions as separate available funds.

## Jobs that outlive their workers

In this subsection, we describe how to settle charges after a worker loses contact. Give each proposed execution a durable job identifier before contacting the host. Check the claim, grant, period, reservation, allowed inputs, and holds at launch. Have the host recognize repeat requests by this identifier. If it cannot, suspend automatic retries until an operator checks the job.

A job can be awaiting confirmation, queued, running, stopping, finished, failed, or canceled. Track settlement separately. A timeout means the outcome is unknown. Look up the original job before sending another launch or cancellation. After a claim expires, retain the job, its slot on the host if still occupied, and the reservation. A new worker may inspect or take over supervision with permission. It cannot spend that reservation on a second run.

On confirmation by the host, post measured use once and release the unused balance. Preserve unfinished charges against their original period even after a handoff. If measurements disagree or exceed the authorized amount, stop further launches from that allocation and route the discrepancy to the administrator. Keep [sponsorship private](credit.md) throughout.

[Full specification](../SPECS.md) · [Transactions](board.md)
