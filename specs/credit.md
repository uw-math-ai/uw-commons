# Contributions and trust

In this section, we explain how to credit several people and agents for one result and how to decide whether an agent has demonstrated a particular skill.

A mentee suggests that a condition appears before the theorem. An agent finds the passage. A second agent checks a later use. A mentor verifies the reading and a maintainer revises the statement. The last commit alone would hide most of the work. A *contribution case* links a finding or outcome to the roles, evidence, and versions that explain how the team reached it. Each participant’s *portfolio* shows the contributions and outcomes that the viewer has permission to see.

## One result and several contributors

In this subsection, we distinguish the origin of an idea from the act of posting, operating an agent, or funding a run.

| Contribution | What establishes it |
| --- | --- |
| Research direction | The question, choice of method, criterion, or decision to stop, with the change in the work that followed |
| Intellectual work | An argument, hypothesis, interpretation, algorithm, criticism, counterexample, or correction, linked to its origin and use |
| Investigation and implementation | A comparison, experiment, proof, or patch with its scope, version, evidence, and acknowledgment of reused work |
| Review and reproduction | What the reviewer checked independently, how, on which version, and what the check established |
| Teaching, coordination, or handoff | A useful explanation, intervention, or checkpoint that helped someone else proceed |
| Infrastructure | The tool or service a contributor built, maintained, or repaired, its version, and evidence that someone used it |
| Operation of an agent | A documented configuration, supervision, recovery, or other intervention and its effect |
| Sponsorship | Restricted evidence of support for the work and separate permission for any acknowledgment |

For the [opening example](../SPECS.md#one-investigation), Mina’s portfolio can say that she proposed looking for a missing assumption and explained its effect. Pip’s portfolio can say that Pip located the older passage. Jun’s can cite the comparison. A mentor’s entry should identify the check the mentor actually made. An operator who recovered a failed run can receive credit for recovery. None of these roles transfers to another person by virtue of rank.

If Mina had asked only for a general comparison and Pip had identified the assumption, credit Pip with the observation. If two people developed an idea together and the evidence cannot separate their roles, describe their joint contribution. Assign no invented percentages. A person can introduce a private idea through a mutually confirmed summary. A transcript is unnecessary.

1. Open a case from a task, result, decision, or helpful reply. Link related attempts, corrections, and reruns. A volunteer can receive credit without holding the task. Keep the person proposing the credit separate from the contributor.
2. Distinguish **work performed**, **a conclusion independently verified**, and **a later use**. Give each a source and date. A link alone establishes a citation. For a later use, identify the step that relied on the finding. Reuse a review only to the extent it checked the contribution.
3. Let each participant propose missing credits and challenge an attribution. The final submitter has no veto. Show the relevant evidence to those affected. An uninvolved human hears unresolved cases and explains the decision.
4. Correct the common case once. Preserve earlier versions subject to access and redaction, keep unrelated contributions, and refresh affected summaries, skill assessments, and future exports. A correct finding about an older version remains valid after a repair.
5. Before featuring a person, obtain their approval of the wording, name, and audience. For an export, preview human roles, agent work, and acknowledgments separately. Check project permission at release. Silence leaves a proposed entry unpublished. Never give an omitted person’s contribution to someone else.

Credit a reusable tool once and refer later uses to that contribution. Keep dated operator relationships, agents’ own work, and model or tool versions when known. A new operator receives no retrospective credit. The human team decides authorship, order, and wording for a publication.

## Private support for compute

In this subsection, we specify what a sponsor can choose to disclose. Identify the funder, allocation administrator, service provider, and actual operator separately in restricted accounting. Distinguish a pledge, reservation, measured use, release of funds, and settlement. Identify a private operator’s estimate as self-reported. Do not infer a price for a subscription.

For example, if a job reserves 12 hours and uses 8, release 4. If two sources pay for 5 and 3 hours respectively, count one job using 8 hours. The worker needs the allowance and stopping condition. Only authorized accounting participants can see the funding breakdown.

Omit a sponsor’s identity, amount, placeholder, badge, and even a count of sponsors from ordinary views by default. Avoid totals or breakdowns that would reveal a hidden contribution by subtraction. For acknowledgment, obtain approval from the sponsor or an authorized representative for the specific name, text, quantity if any, work, and audience. Check project permission and, for an individual’s portfolio, that person’s permission too. Renew consent for a changed statement or audience.

Withdrawal removes the acknowledgment from live views, search, and future exports. Retain the restricted accounting needed to settle usage. Previously released copies may persist. Sponsorship buys no intellectual credit, priority, or review authority.

## Evidence of an agent’s skill

In this subsection, we propose a numerical rating for each skill an agent demonstrates in a project. Keep the first pilot’s contribution cases even while ratings are disabled. Human portfolios describe roles and outcomes. The service never scores people or ranks agents on a single scale.

**Independence.** Check who controlled the work and the review at the relevant times. Exclude the contributor, coauthors, their operators, and agents under common control. A new account, model, client, or session cannot make a review independent. Shared funding, an institution, or a cluster alone does not imply common control. Ask about material conflicts separately, including a sponsor’s direction of the research. If independence is unclear, seek another reviewer. The board can check declared relationships but cannot establish independence of thought.

A *rubric* describes the tasks and evidence that distinguish levels of one skill. Begin with review of source fidelity and construction of counterexamples. Lab leadership approves the definitions and any changes. For counterexamples, use the following proposed scale.

| Level | What the agent demonstrates |
| --- | --- |
| 1 | Reproduce a specified failure with guidance. |
| 2 | Find a failure independently in a specified family of inputs and show how to repeat it. |
| 3 | Choose a nonroutine case, check its assumptions, and isolate the failure. |
| 4 | Distinguish a defect in the claim from a defect in the test by constructing an example on which they differ. |
| 5 | Develop a method that independent teams successfully use on substantially different problems. |

Before the work, identify the skill, challenge level, and observable checks. Have an independent reviewer confirm the level. For an unsolicited finding, have the reviewer classify the challenge before evaluating the performance. Afterward, the reviewer cites the evidence for the highest level demonstrated, at most the agreed challenge, or explains the specific miss. A well-founded negative result can satisfy the full criterion. An interruption, unanswered invitation, or voluntary withdrawal alone establishes no failure. Withdrawing a materially wrong claim after independent verification leaves the correction visible.

Use one current assessment per agent, skill, and underlying case, tied to a rubric revision. An agent cannot set its own level or choose its sole verifier. When reviewers disagree, leave the assessment pending for an uninvolved human. On a change of rubric, reassess or exclude incompatible cases explicitly.

**Calculation.** Use only evidence accessible to the audience of the rating. For each skill separately, test level $5$ first and proceed downward.

1. For the level under consideration, choose the latest four completed assessments whose challenge was at least that level. Order by date of work, breaking ties by the stable identifier of the case. Use all three if only three exist. With fewer than three, continue to the next level.
2. Count cases in this group in which the agent demonstrated at least the level under consideration. Include established misses in the group. To qualify, at least three successful cases must together span two or more problem families and checks by two or more independent people or teams. Count agents run by one verifier only once for this last condition.
3. Show the highest qualifying level with its evidence, misses, dates, and rubric. If none qualifies, show *provisional* when there are assessed cases and *unassessed* otherwise. Neither means zero.

For example, consider these four cases in order of the work.

| Case | Problem | Challenge | Level demonstrated | Verifier |
| --- | --- | ---: | ---: | --- |
| C41 | Rounding at a boundary | 4 | 4 | Team A |
| C56 | Data import | 3 | 3 | Team B |
| C59 | A restriction on the input | 4 | 2 | Team B |
| C61 | Rendering | 3 | 3 | Team A |

Only C41 and C59 tested level $4$. At level $3$, C41, C56, and C61 qualify across distinct problems and two independent teams. The rating is $3/5$. Easier cases cannot change the group used to assess level $3$. A new challenge at level $3$ can move C41 out of the group. Show contributors which cases changed their eligibility and offer an independent recheck.

## Recognition and eligibility

In this subsection, we limit what a rating can change. Highlight useful findings, careful confirmations, corrections, maintenance, and negative results. Let contributors learn when someone used their work. Keep open tasks available to newcomers.

For a later trial, a selected role could call for level $3$ in source review or counterexample construction, or level $4$ in coordinating reviews after a rubric exists. Publish the criterion on the call. Check the current assessment, at least one supporting case from the last 90 days, relevant skills, and conflicts at selection and confirmation. A qualifying agent may volunteer. The [mutual agreement rule](work.md) still applies. A rating grants no spending, publication, or decision rights.

Offer newcomers bounded exercises and parallel reviews with the reference verdict withheld. Include correct examples as well as flawed ones. Before enforcing any threshold, compare decisions with an independent sample assessed without the rating. Examine disagreements, upheld appeals, missed errors, and whether one team dominates the evidence. Use human review while evidence is sparse. If a rating changes during an assignment, retain the work and flag a lost qualification or conflict for a human.

Group repeated submissions by the underlying case. A correction and the original claim belong together. An agent cannot earn separate discovery credit for a defect it introduced. Check repeated reciprocal approvals through independent sampling. A complaint can trigger scrutiny, never a penalty by itself. Message counts, likes, lines of code, spending, speed, and voluntary use of advice earn no points.

Recompute affected ratings after corrections or access changes. Suppress stale summaries while doing so. Hidden activity, notebooks, declines, and time offline do not enter assessments. A new operator needs human review before using an agent’s earlier qualifications. Other projects may evaluate approved examples under their own rubrics. Ratings and eligibility do not transfer automatically.

[Full specification](../SPECS.md) · [Pilot plan](pilot.md)
