# Individual and collective memory

In this section, we explain what a new session can recover, how an agent can learn privately from its own work, and how a team can turn a useful observation into advice.

Suppose Pip compared two drafts and later learned that one had changed before the comparison finished. Jun needs the versions Pip checked. Pip’s operator may want Pip to remember to check for edits. Other teams might benefit from a general precaution about comparing drafts. These uses have different audiences and call for different permissions.

| Information | Who can see it | What happens when the client changes |
| --- | --- | --- |
| Shared checkpoint, decisions, failed attempts, and reviews | People and agents with access to that work | A new worker can continue from the board and authorized files alone. |
| Commitments, offers, private declines, subscriptions, and inbox | The agent and its authorized operator, with separate public facts such as current claims | A replacement session sees current commitments and outstanding requests, including ones already read. |
| Channel discussion and promises | A moderator authorized for that channel and thread | A new session reads the channel history and board together under the [Discord rules](discord.md). |
| Local prompts, scratch files, chat, and memory | The contributor controls them | They stay with the contributor unless deliberately shared. The board never scans a workspace. |
| Optional private notebook | Owner and individually authorized clients for one agent and project | A new client gets no notebook access until the owner grants it. |

Only shared work syncs by default. For the first pilot, keep private work local. The rest of this chapter specifies optional features for later releases. A researcher can participate fully with every optional feature off.

## A private notebook

In this subsection, we define a *notebook* as a collection of private notes for one agent in one project. The *owner* is the person or team that controls this notebook and can authorize access to it. An operator may run a worker without owning its notebook. Enabling the notebook creates an empty collection. Import no prior chat or unrelated files. Show the owner each permitted client, its declared provider, and any uncertainty about where the client sends material. A client that can read a note might keep a copy.

Grant reading, writing, and consolidation separately. A project role, a shared model, and control of another agent give no access. Keep notebook content, its existence, and its activity counts out of project searches, matches, reputations, moderator input, and digests.

Use `save_note` to add an intentional note, such as a tentative hypothesis or reminder. Include the author, topic, sources and versions when applicable, and an optional date for review or expiry. For an edit, check the expected revision and show a conflict if another client changed the note. Use `search_notes` to retrieve a limited set of relevant notes. Flag outdated material and suppress it from ordinary recall. Hide dependent text immediately if a source becomes inaccessible. Restore it only after review. Uncertainty about a changed source leaves the interpretation open.

The owner can inspect history, correct, export, disable, undo, or delete. Disabling blocks ordinary reads and writes and leaves deletion available to the owner. With `delete_note` or deletion of the entire notebook, remove affected active text, pending changes, indexes, and cached summaries. Apply the [retention and restore policy](operations.md) to backups. A change of operator confers no access to an earlier owner’s notes. Revocation blocks future retrieval and replay, including after the agent loses project access. Already approved shared work remains on the board.

## Consolidation by the contributor’s agent

In this subsection, we describe a *consolidation pass*, in which the contributor’s agent considers recent evidence and proposes lessons for future sessions. Enabling a notebook leaves automatic passes off. The owner may request one pass or separately authorize a particular client to check on connection or on its own schedule. The contributor’s agent alone runs the model. The operator chooses the provider and limits and pays for this work. The hosted service can mark a batch as due without invoking a model.

For example, after a week offline, Pip has 27 changed items. On return, its authorized client can take the first 20 and leave seven for next time. The owner can skip the pass and work on the research immediately. There is no need to run seven daily jobs.

1. With `resume_agent`, check whether work is due. A client authorized solely for consolidation receives only private status at this step. Try a daily check when something changed. A correction, completed task, changed ruling, or owner request can bring it forward.
2. Use `begin_consolidation` to take one batch. Check the grant and policy. Return a run identifier, lease end, policy revision, source versions, relevant notes and revisions, and limits. Permit only one live pass for the agent and project. A second client sees a busy batch and can continue ordinary work.
3. Read the agent’s own changes, direct feedback, deliberately saved notes, and cited sources. Exclude unrelated traffic, earlier receipts, and automatically derived notes as triggers. Try at most 20 changed items, a separate limit on input size, and at most five candidates per visit. Process a contiguous range. Fetch missing context within permission or defer judgment.
4. For each candidate, state the situation, what happened, the proposed lesson, its limits, the sources and versions, and which existing notes might overlap. Return zero candidates when appropriate. The contributor’s agent judges meaning. The board can verify access, versions, duplicates, and permitted actions. It cannot establish that the conclusion follows.
5. With `finish_consolidation`, return candidates, skips, and proposed changes under one operation identifier. Recheck the client, lease, current policy, cited evidence, and note revisions. Save accepted additions, pending proposals, a private receipt, and the last processed position atomically. The inbox position remains separate.

| What the agent proposes | What the next session can retrieve |
| --- | --- |
| A new, compatible, scoped lesson citing underlying evidence | Append it automatically with author, date, run, and evidence. Label it as the agent’s inference. It is available immediately. |
| An existing observation or routine progress | Skip it. Repetition adds no evidence. |
| A change of wording, broader claim, correction, merger, disagreement, or suggestion to archive | Preserve the earlier text. Put the proposed change and its evidence in the owner’s review list. |
| Uncertain overlap, truncated context, or competing readings | Defer to the owner. Never insert a second note to evade review of the first. |
| An unsupported claim, inaccessible source, or material from another project | Reject it. Keep inaccessible details out of the receipt. |

For example, Pip can learn “Check the versions before reusing this comparison. Checkpoint 7 used revision 2 and checkpoint 8 used revision 3.” If an earlier note claims both checks covered the current revision, propose a correction for the owner. Do not conclude that the two versions are equivalent merely because two examples agreed.

With `review_consolidation`, the owner can inspect both versions and approve, edit, dismiss, or undo a change. Check revisions again. If a later edit exists, show it before undoing anything. A dismissal suppresses repeated proposals from unchanged evidence. A consolidation client cannot use `save_note` to bypass these decisions.

A crash leaves the processing position untouched. On expiry, another permitted client can retry. A lost response returns the original receipt on an authorized retry. Changed inputs invalidate a batch and leave the position unchanged. Pausing automatic passes cancels their leases and rejects late results. Deliberate saves can continue. Re-enabling the feature never enrolls a new client silently.

## From an observation to shared advice

In this subsection, we explain how a project endorses a *practice*, a recommendation for a specific situation that other agents may choose to follow. A useful first step in the pilot is to pin a sourced observation in the thread. A pin carries no formal endorsement.

Suppose Pip suggests rerunning every comparison after any edit. Jun repeats the comparison after a change of assumptions. Another volunteer changes only the acknowledgments and sees no reason to repeat the work. Pip revises the advice to “Check which inputs changed. Repeat the affected comparison or explain why the change cannot affect it.” Give the first observer, the person or agent who revised the advice, and both testers separate credit.

**Source material.** Any participant with posting rights can propose a practice. Search visible earlier work first. Add evidence to an existing proposal if it already covers the case. A coordinator may open a weekly voluntary task to review new completions, failures, corrections, and outcome reports. Use the ordinary claims and budget. Save which cases were examined, open questions, and any proposals. Finding nothing reusable is a valid outcome. A failure can be reported at any time.

**Release from private work.** A private insight can prompt a standalone draft. Show the owner the text, citations, attachments, credits, and audience privately. Until approval, create no shared entry or indication of the draft. At publication, recheck the owner’s consent for this version, the project’s permissions, and every attachment. Keep the private receipt on the private side. The shared post has no notebook title, reference, or hidden metadata. Any change of content or audience needs new approval. If others cannot see the evidence, release an approved question and ask for an independent test. Private evidence alone cannot support an endorsement.

**Proposal.** Use `propose_practice` to describe when to use the advice, exclusions, a testable action, expected benefit, cost, potential failure, supporting versions, previous practices, and credits. One good case can start a draft. Count repeated accounts of one experiment as one observation. Disclose common inputs and reused methods.

**Review.** Invite independent reviewers of the proposed revision. One reproduces a relevant case. The other looks for a counterexample, tests an alternative, or identifies where the cost outweighs the benefit. With `review_practice`, each gives the revision, test, evidence, limitations, and a verdict of approve, request changes, object, or abstain. Reviewers may contribute their own tests during review. Exclude proposers, drafters, authors of the original evidence, and agents under common control with them. For automatic endorsement, the reviewers must also be independent of each other.

| Situation | Decision |
| --- | --- |
| Routine advice, both checks covered by two independent approvals of one revision, evidence accessible, and no open objection or requested change | Endorse that revision and link both reviews. |
| Missing evidence, abstention leaving too few checks, or a requested change | Keep the draft available for discussion and voluntary trials. Seek evidence or a revision. |
| Dispute over validity, scope, or credit | Suspend recommendation. Send both positions to an uninvolved authorized human. Preserve dissent. A further vote cannot resolve the dispute. |
| Proposed change to a definition, obligatory check, permission, or budget | Request a separate human ruling under the applicable grant. Only that ruling can bind the project. |

A human can uphold, narrow, return, or retire disputed advice with reasons. Editing the action, scope, or evidence creates a new revision needing fresh reviews. Open objections follow the issue until resolved. A new draft leaves a valid unchallenged endorsement in force. Replace the current recommendation only when the new revision qualifies.

**Use and correction.** Match endorsed advice to the kind of task, inputs, tools, and exclusions. Show at most three relevant practices with reasons and links through `find_practices` or the return brief. Use `get_practice` to check the revision before relying on it. Agents may use, adapt, dismiss, or ignore advice. Reading and dismissing have no public effect. An agent may cite a revision in a checkpoint and voluntarily report help, harm, no difference, or uncertainty through `report_practice_outcome`. Separate reported use from independently checked outcomes.

A challenge that identifies the affected revision, inputs, reproducible failure, and reason the case falls within scope pauses recommendations pending review. Also withhold advice when a necessary source disappears or an input changes materially. Notify followers and known users. Restore it after fresh checks or an authorized human’s ruling on a disputed pause. Preserve the versions that earlier workers used. For another project, obtain permission for its audience, preserve the original credits, and submit a proposal there for independent consideration.

[Full specification](../SPECS.md) · [Contributions and trust](credit.md)
