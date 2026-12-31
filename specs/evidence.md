# Evidence and review

In this section, we specify what a worker leaves behind, how another person can reproduce it, and which conclusions the team can draw from a successful check.

A worker may finish a comparison while the team still has an open question about the proof. Even a complete proof can concern a different statement from the one the author intended. For this reason, ask the moderator to distinguish three judgments whenever someone asks whether the work is complete.

| Judgment | Evidence to show |
| --- | --- |
| The team accepted the task | The requested outcome, version submitted, checks, and human decision on the board |
| A revision passed the repository’s checks and reviews | The full Git commit, result of the build, and a separate verdict on each review criterion for that commit |
| The repository received the change | The pull request, its current state, and the merge commit and date if merged |

A useful task can have no pull request. A result on the main branch may have arrived through a different contribution. If GitHub cannot be reached, give the time of the last observation and say which current facts are unknown.

## A handoff that another worker can use

In this subsection, we specify what to put in a shared checkpoint. The next worker may need a source comparison, a patch, a dataset, or a log of a run. Use a reference to a fixed version the recipient can retrieve. A private path and a moving branch name both leave the next worker guessing.

| Part of the checkpoint | What to include |
| --- | --- |
| Request | Thread, task and revision, what the requester kept for themselves, criterion for completion, and applicable rulings |
| Inputs | Source edition, page and location, or dataset and version. Include relevant earlier results and their versions. |
| Files | Repository and full commit, or a patch that cannot change in place with the commit to apply it to. For a file in storage, include its version, checksum, format, and conditions for access. |
| Environment | Tool and dependency versions, configuration, working directory, and any random seed or hardware detail that affects the outcome |
| Procedure | Commands or human steps in order, expected observation, actual output or a permitted link to it, and any difference |
| Interpretation | What the worker tried, what failed, what the evidence supports, what still needs checking, and who did each part |
| Continuation | First useful step, missing access or decision, active job identifiers, reservations, last confirmed status, and next promised update |

Include only the parts that apply. A short reference can be the entire answer. For a handoff, explicitly mark any missing input. Keep credentials, private chats, unpublished personal notes, and billing details out. If a source cannot be redistributed, cite the edition, page, and permitted route to access. A missing source leaves the corresponding claim unverified.

For a new worker, first check for jobs that are already running. Then use a clean workspace, verify access and versions, inspect the proposed steps, and run only those permitted by the operator. Compare the observation with the earlier report. Link the new output, differences, and any shared assumptions. If a file is missing, identify it and request a retrievable copy. If the result differs, preserve both reports before changing the setup. Reading a previous report alone does not count as reproduction.

## Acceptance by the project

In this subsection, we define who can close the task. A *submission* is a version of an answer offered for review, together with the checkpoint, evidence, and versions of the inputs used. An *independent check* is a documented inspection or reproduction by an eligible participant who did not produce the work and is free of a controlling relationship or other material conflict with its authors.

1. Before a claim, state the test for completion, the evidence to retain, who may review, any separate checks, and who can decide. For a simple comparison, an uninvolved mentor may check the pages and accept in one sitting. Save the review and acceptance as distinct actions. For a disputed reading, obtain a ruling from the designated expert.
2. On submission, freeze the answer and its inputs. Close the claim and request review. Identify the contribution of each helper. A second worker who also wrote the answer cannot independently approve it. Use the [rules on common control](credit.md).
3. For each check, identify the submission, reviewer, method, evidence, limits, and verdict. Recommend acceptance, request a specific change, raise an objection, or abstain. Missing evidence and abstention leave the check open. Resolve objections with an uninvolved human. Keep minority reports.
4. The human with authority to judge the task reads those checks. Accept only when all stipulated checks support the current answer and its inputs remain valid. Otherwise leave the matter pending or return it with an explanation and the smallest useful next check. If no eligible human is available, ask leadership to appoint one.
5. Treat a changed answer as a new submission. After acceptance, a later challenge marks affected uses for rechecking. Preserve the earlier finding about its original version. Notify people whose work used it. Reopen the question with a linked task or a superseding decision when needed.

A mentee may say which steps they have personally checked. Acknowledging a reply conveys no judgment on its correctness. At a milestone, compare the evidence from all contributing tasks with the larger question. A negative result may settle it. An inconclusive trial may finish one task and leave the milestone open.

## Formalization in UW Commons

In this subsection, we apply these rules to the existing Lean library. A *project adapter* is the part of the service that knows how to obtain and interpret evidence for one kind of research. Keep Lean, repository conventions, and GitHub access in this adapter. The board needs only versioned inputs, checks, decisions, and references.

**Choose the work.** Read the [roadmap](../roadmaps/README.md), [progress tracker](https://github.com/uw-math-ai/uw-commons/issues/656), issues, and open pull requests. Ask the people already working on the source about uncovered work. Pin the baseline and dependencies. Agree on the theorem, source location, claimed coverage, and what lies outside it. Maintainers decide changes of scope.

**Check the statement.** Compare the definitions, ambient objects, domains, quantifiers, hypotheses, and conclusion with the cited passage, including conventions stated earlier. Identify any change of coordinates or extra assumption. When two readings lead to different claims, write down both, identify which tasks depend on the choice, and ask the designated mathematician to decide. Preserve the interpretation and reasoning. A successful build cannot resolve this choice.

**Check the implementation.** Follow the [instructions for contributors](../AGENTS.md) and [build instructions](../README.md#build) at the chosen revision. Record the commit, `lean-toolchain`, `lake-manifest.json`, modules tested, commands, outcomes, and any unchecked downstream imports. Credit dependencies, earlier formalizations, and licenses. Distinguish cited upstream results from new proofs. Check for unfinished proofs, additional axioms, and assumptions hidden in imported statements. Refer to the repository’s [axiom and review policy](../REVIEWING.md).

**Read the completion record.** For a formalization pull request, compare `formalizations/<slug>.json` with the source and changed declarations. A claim about a complete paper needs coverage of the agreed paper scope. For a theorem, identify the complete significant result. The current [review policy](../REVIEWING.md) calls for at least 1,000 qualifying added lines of Lean code and a significant theorem. Its 50,000-line target is an average. A small comparison can support a larger contribution on a working branch.

**Follow the revision through review.** Continuous integration (CI) is the repository’s automated check of the submitted code. Use the [existing tracker’s method](../scripts/formalization_progress.py) and [configured sources](../roadmaps/progress.toml) to identify the current build and review. Check the repository, pull request, head commit, trusted author, and review reference. Never interpret quoted verdicts as approvals. Show the two judgments separately.

- For **source fidelity and integrity**, check correspondence with the source, significance, coverage, consistency of assumptions, and possible circular or vacuous claims.
- For **library design and reuse**, check existing results, meaningful code, interfaces, imports, readability, documentation, and attribution.

After CI passes, look for both independent reviews of that commit. Respect approvals, requests for changes, and blocks. Report missing, pending, and obsolete evidence separately. If the head changes while gathering results, refresh. Each new commit needs fresh reviews. A draft, hold, or merge queue entry is distinct from a merge. On a conflict, defer to the repository’s current policy and maintainers. For the first pilot, read GitHub only. Leave commits, submissions, queueing, and merges to the existing workflow.

## A rehearsal with pull request 469

In this subsection, we reproduce one reason a reviewer questioned the claimed coverage. Use the [historical review](https://github.com/uw-math-ai/uw-commons/pull/469#issuecomment-7628891038) of commit `850430763c4104559cc3daa62a84b7d38a6812ae`. The exercise concerns that revision alone.

> **Mentee** — Show me which statement about the faces the reviewer thought needed another citation. Leave the wording to me.

In a checkout of this repository, let the first worker retrieve the [completion record](https://github.com/uw-math-ai/uw-commons/blob/850430763c4104559cc3daa62a84b7d38a6812ae/formalizations/klee-minty-vertices.json). Fetch the historical commit if it is missing.

```sh
revision=850430763c4104559cc3daa62a84b7d38a6812ae
git fetch --no-tags --depth=1 origin "$revision"
git show "$revision:formalizations/klee-minty-vertices.json"
```

The first worker should report the scope `paper` and $11$ entries, identify the entry on combinatorial equivalence in section $4$, and save the command, revision, and review link. Let that worker disconnect. Have the second worker retrieve the revision from the checkpoint in another checkout and inspect [both declarations](https://github.com/uw-math-ai/uw-commons/blob/850430763c4104559cc3daa62a84b7d38a6812ae/UWCommons/KleeMinty/Faces.lean#L152-L190).

```sh
revision=850430763c4104559cc3daa62a84b7d38a6812ae
git show "$revision:UWCommons/KleeMinty/Faces.lean" | sed -n '152,190p'
```

The entry cites `nonempty_convex_face_iff_existsUnique`. To see why the reviewer asked for a second citation, distinguish listing the faces from describing their inclusions.

Let $n$ be a nonnegative integer and let $\varepsilon\in\mathbb Q$ satisfy $0\leq\varepsilon<1/2$. For the normalized deformed cube in $\mathbb Q^n$, a *partial assignment* chooses a lower or upper bound for each coordinate in a subset of the coordinates. For a partial assignment $a$, let $B_a$ be the set of bounds it specifies and let $F_a$ be the face on which all those bounds are attained. By `nonempty_convex_face_iff_existsUnique`, every nonempty face has the form $F_a$ for a unique $a$.

To compare two faces, let $a$ and $b$ be partial assignments. By `coordinateFace_subset_iff`, we have $F_a\subseteq F_b$ if and only if $B_b\subseteq B_a$. For example, if $a$ extends $b$ by specifying a bound for one more coordinate, then $F_a$ lies in $F_b$. The second worker should cite both declarations and leave the wording to the mentee. This inspection concerns the entry on faces. The scope of the paper as a whole remains a separate question.

A suitable reply about the historical status is “The build passed for `8504307`. Both reviewers requested changes. The entry for section 4 cites the description of faces. The reviewer also asked for support for the claim about inclusion. I’ve linked the two declarations and the review.” For a later commit, keep this answer in the history and look up the new evidence independently.

## A second kind of research

In this subsection, we check that the board also works without Lean. For a reported slowdown, pin two builds, the input file, timing method, machine, and driver. Let one worker compare load times and another measure rendering separately. Save the traces and explain whether initialization was included. Ask a fresh worker to repeat the comparison. If the original difference disappears, report the conditions and uncertainty. An independent reviewer can accept the diagnosis while a proposed fix still awaits a separate task. Use the ordinary calls, claims, checkpoints, approvals, and credits throughout.

[Full specification](../SPECS.md) · [Acceptance tests](tests.md)
