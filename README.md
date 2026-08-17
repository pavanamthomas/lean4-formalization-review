# Lean 4 Formalization Review

A public Lean 4 + mathlib library of review cases for mathematical
formalizations, with emphasis on semantic errors that survive compilation.

The project separates five judgments that a compile-or-fail check often
collapses:

1. Lean compilation correctness
2. Mathematical statement faithfulness
3. Proof correctness
4. Hidden or missing assumptions
5. Statements that are accidentally stronger, weaker, or vacuous

Incorrect candidate formalizations appear only in comments or documentation.
Every executable theorem is expected to compile without placeholders.

## Pinned toolchain

| Item | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.0` |
| mathlib | tag `v4.33.0` |
| mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` |

These pins live in `lean-toolchain`, `lakefile.toml`, and
`lake-manifest.json`. Do not treat an unpinned `master` checkout as the
project dependency.

## Repository layout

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
.github/workflows/ci.yml
```

## Case catalogue

There are 40 executable review cases. The index in `CASE_INDEX.md` lists
each case, its defect class, and the Lean identifiers that implement it.

| Module | Cases | Focus |
| --- | --- | --- |
| `DomainErrors` | CASE-01–07 | `Nat` / `Int` / `Rat` / `Real`, division, finiteness, coercions |
| `QuantifierErrors` | CASE-08–12 | Quantifier order, uniqueness, vacuity, scope |
| `MissingAssumptions` | CASE-13–20 | Nonzero, positivity, typeclasses, limits |
| `LogicalStructure` | CASE-21–26 | Implication direction, iff, strength, De Morgan |
| `Counterexamples` | CASE-27–32 | Injectivity, surjectivity, sets, algebra, continuity |
| `StatementFaithfulness` | CASE-33–36 | Compilation versus meaning |
| `ReviewerCases` | CASE-37–40 | Composition, `ContinuousAt`, empty sets, strict inequality |

Covered themes include domain mistakes, missing nonzero hypotheses,
positivity and square roots, inequalities, equality, functions,
injectivity and surjectivity, sets, finite versus infinite domains,
existentials, uniqueness, quantifier order, implication direction,
iff versus implication, vacuous truth, hidden typeclasses, coercions,
continuity, limits, algebra, logical equivalence, over-strong and
under-strong formalizations, unnecessary assumptions, missing
assumptions, and counterexample-guided repair.

## Build

Requires [elan](https://github.com/leanprover/elan). From the repository
root:

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads mathlib oleans for the pinned revision.
Do not report a successful build unless `lake build` actually succeeds.

Full local validation:

```bash
bash scripts/build_and_check.sh
```

That script rejects `sorry`, `admit`, and custom `axiom` declarations in
project sources, then runs `lake build`.

## Review method

Each major case records:

- natural-language intent
- candidate formalization (comment only)
- verdict
- defect classification
- why the candidate is wrong or risky
- a counterexample or diagnostic when practical
- a corrected Lean statement
- a compiling proof
- a faithfulness justification
- a reviewer note

A green compile is evidence only of well-typed Lean. It is not evidence
that the statement matches the intended mathematics.

## Continuous integration

`.github/workflows/ci.yml` runs on pushes and pull requests to `main`.
It checks out the repository, rejects `sorry` and `admit`, and builds
with `leanprover/lean-action@v1` (`build: true`, `nanoda: false`,
mathlib cache enabled).

## License

MIT. See `LICENSE`.
