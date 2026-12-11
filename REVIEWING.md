# Reviewing UW Commons

Lean CI builds every tracked module and audits the axioms of library
declarations, including private declarations. The allowlist is
`propext`, `Classical.choice`, and `Quot.sound`.

After CI passes, independent reviewers compare the submitted commit against
the following criteria. Their reports identify the commit, the criterion,
and evidence at a source page or changed declaration. Any new commit needs
a fresh review. A maintainer can request another round with `/review`.

| Criterion | What to check |
| --- | --- |
| Source fidelity and integrity | Compare the statement, quantifiers, and hypotheses to the cited result. Look for inconsistent hypotheses, vacuity, circular definitions, and concealed assumptions. |
| Library design and reuse | Verify prior-art claims against the pinned dependencies. Check definitions and API shape, import cost, names, documentation, proof readability, attribution, and scope. |

Use **approve**, **request changes**, or **block**. Reserve a block for a
fidelity or integrity failure. Include a specific change for each actionable
finding. Maintainers decide changes to roadmap scope, review policy, and
shared infrastructure. The implementation worker may queue its own
Lean-only submissions once CI and both reviews approve the current commit.
GitHub validates the resulting merge group before it lands.

This process follows the [Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap)
and [Tau Ceti review](https://github.com/TauCetiProject/TauCetiReview) model.
