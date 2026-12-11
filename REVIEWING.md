# Reviewing UW Commons

Lean CI builds every tracked module and audits the axioms of library
declarations, including private declarations. The allowlist is
`propext`, `Classical.choice`, and `Quot.sound`.

Formalization PRs must add at least **1,000 Lean code lines** and prove at
least **one complete significant theorem**. Plan for one or more complete
papers per PR and an average of **50,000 added Lean code lines**. Blank lines,
comment-only lines, and whitespace-only edits are excluded from the CI count.
Generated padding, duplicated upstream proofs, and artificial restatements
fail library review. Keep unfinished work on the working branch.

Add a `formalizations/<slug>.json` completion record. CI checks its source
references and verifies that every listed declaration is a theorem defined
in the named changed library module. Use the theorems that deliver each
claim. A coherent bundle can cover more than one paper. Reviewers verify
significance and full source coverage against the completion record.

```json
{
  "scope": "paper",
  "papers": [
    {
      "citation": "Author, title, venue, year",
      "source": "https://example.org/paper",
      "results": [
        {
          "reference": "Theorem 2.1, both directions",
          "declaration": "UWCommons.Example.main_theorem",
          "file": "UWCommons/Example/Results.lean"
        }
      ]
    }
  ]
}
```

Use `"scope": "theorem"` for a contribution delivering one or more individually
complete significant results. A paper-scope record maps all results in the
agreed paper scope and explains cited upstream coverage in the PR.

After CI passes, independent reviewers compare the submitted commit against
the following criteria. Their reports identify the commit, the criterion,
and evidence at a source page or changed declaration. Any new commit needs
a fresh review. A maintainer can request another round with `/review`.

| Criterion | What to check |
| --- | --- |
| Source fidelity and integrity | Verify the completeness and significance of the source results and all claims in a paper-scope record. Compare the statement, quantifiers, and hypotheses to the cited result. Look for inconsistent hypotheses, vacuity, circular definitions, and concealed assumptions. |
| Library design and reuse | Check meaningful code size and reject padding or repetition. Verify prior-art claims against the pinned dependencies. Check definitions and API shape, import cost, names, documentation, proof readability, attribution, and scope. |

Use **approve**, **request changes**, or **block**. Reserve a block for a
fidelity or integrity failure. Include a specific change for each actionable
finding. Maintainers decide changes to roadmap scope, review policy, and
shared infrastructure. The implementation worker may queue its own submissions containing Lean
and their completion record once CI and both reviews approve the current commit.
GitHub validates the resulting merge group before it lands.

This process follows the [Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap)
and [Tau Ceti review](https://github.com/TauCetiProject/TauCetiReview) model.
