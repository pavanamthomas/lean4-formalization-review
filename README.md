# lean4-formalization-review

Forty review cases for mathematical formalizations, aimed at errors that survive `lake build`.

Incorrect candidates live only in comments or documentation. Every executable theorem is expected to compile without placeholders. No `sorry`, `admit`, or custom `axiom` in project sources.

A green compile is evidence of well-typed Lean. It is not evidence that the statement matches the intended mathematics. The files separate compilation from faithfulness, from proof correctness, from missing hypotheses, and from statements that came out stronger, weaker, or vacuous.

## Toolchain

| Item | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.0` |
| mathlib | tag `v4.33.0` |
| mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` |

Pins live in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. An unpinned `master` checkout is not this project.

## Layout

```
FormalizationReview.lean
FormalizationReview/
  StatementFaithfulness.lean
  DomainErrors.lean
  QuantifierErrors.lean
  MissingAssumptions.lean
  Counterexamples.lean
  LogicalStructure.lean
  ReviewerCases.lean
CASE_INDEX.md
AUDIT_CHECKLIST.md
scripts/build_and_check.sh
scripts/check_no_sorry.sh
```

## Cases

`CASE_INDEX.md` lists each case, its defect class, and the Lean identifiers.

| Module | Cases | Focus |
| --- | --- | --- |
| `DomainErrors` | CASE-01–07 | `Nat` / `Int` / `Rat` / `Real`, division, finiteness, coercions |
| `QuantifierErrors` | CASE-08–12 | Quantifier order, uniqueness, vacuity, scope |
| `MissingAssumptions` | CASE-13–20 | Nonzero, positivity, typeclasses, limits |
| `LogicalStructure` | CASE-21–26 | Implication direction, iff, strength, De Morgan |
| `Counterexamples` | CASE-27–32 | Injectivity, surjectivity, sets, algebra, continuity |
| `StatementFaithfulness` | CASE-33–36 | Compilation versus meaning |
| `ReviewerCases` | CASE-37–40 | Composition, `ContinuousAt`, empty sets, strict inequality |

CASE-09 encodes metric ε-δ as a custom `MetricLimit` (and the swapped-quantifier cousin `LocallyConstantLimit`). Those definitions are not proved equivalent to mathlib `Tendsto f (𝓝 a) (𝓝 L)`.

Each major case records intent, a candidate (comment only), a verdict, a defect class, why the candidate is wrong, a counterexample when practical, a corrected statement, a compiling proof, and a short note.

## Build

Requires [elan](https://github.com/leanprover/elan).

```bash
lake exe cache get
lake build
```

Full local validation: `bash scripts/build_and_check.sh` (placeholder rejection, then `lake build`).

CI on `main` checks out the repository, rejects `sorry` and `admit`, and builds with `leanprover/lean-action@v1` (`build: true`, `nanoda: false`, mathlib cache enabled).

## License

MIT. See `LICENSE`.
