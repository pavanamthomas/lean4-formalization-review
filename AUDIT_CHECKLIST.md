# Formalization audit checklist

Use this checklist when reviewing a candidate Lean
statement. A pass on compilation is only item 1.

## 1. Compilation correctness

- [ ] The declaration is well-typed Lean 4.
- [ ] It uses current mathlib names for the pinned toolchain.
- [ ] It contains no `sorry`, `admit`, custom `axiom`, or unsound placeholder.
- [ ] A successful compile has not been treated as a successful formalization.

## 2. Statement faithfulness

- [ ] The main operation matches the source language (`+` versus `*`, `/` versus `∣`).
- [ ] The carrier matches the source language (`ℕ`, `ℤ`, `ℚ`, `ℝ`, a subtype, a set).
- [ ] Coercions were inspected: `Nat` division, `Int` division, and field division are different.
- [ ] The statement is not a true sibling theorem about a different claim.

## 3. Proof correctness

- [ ] The proof proves the stated theorem, not a weaker local goal that was edited away.
- [ ] Automation (`norm_num`, `simp`, `linarith`) was not allowed to change the meaning of `/` or `⁻¹`.
- [ ] No hypothesis was added solely to make a tactic succeed if that hypothesis is absent from the intent.

## 4. Hidden or missing assumptions

- [ ] Division, inversion, and cancellation include `≠ 0` when required.
- [ ] Square roots and ordered multiplication include nonnegativity or a sign hypothesis.
- [ ] Typeclasses match the algebra (`Group` versus `CommGroup`, `Finite` versus an arbitrary type).
- [ ] Filters used for uniqueness of limits are nontrivial.
- [ ] Continuity statements name the domain: `Continuous`, `ContinuousOn`, or `ContinuousAt`.

## 5. Incorrect domains and types

- [ ] `ℕ` was not used where the text means `ℤ` or `ℝ`.
- [ ] Truncated subtraction and integer division were not used as field operations.
- [ ] Finite facts were not stated for infinite types.

## 6. Quantifier scope and order

- [ ] `∀∃` versus `∃∀` was checked against the intended uniformity.
- [ ] Epsilon-delta prefixes were not swapped.
- [ ] Pointwise bounds were not recorded as uniform bounds.

## 7. Strength, vacuity, and uniqueness

- [ ] `∃` was not upgraded to `∃!` unless uniqueness is intended and true.
- [ ] An infinitely strong slogan was not weakened to a single example.
- [ ] Empty hypotheses (`n < 0` on `ℕ`, `x ∈ ∅`, `Tendsto` along `⊥`) were flagged as vacuous.
- [ ] `↔` was not replaced by a one-directional `→` without comment.
- [ ] The converse of the intended implication was not substituted for the claim.

## 8. Counterexample-guided repair

- [ ] A concrete counterexample was produced when the candidate is false.
- [ ] The repair restored the intended claim instead of shrinking the conclusion until it became easy.
- [ ] Unnecessary hypotheses were removed (this strengthens the theorem toward the intent).
- [ ] Necessary hypotheses were added (this is not the same as weakening the claim).

## Repository verification

Run these checks before calling the library ready:

1. Targeted `lake build` of modules under development.
2. Complete `lake build`.
3. `bash scripts/check_no_sorry.sh` (no `sorry` or `admit` in project `.lean` files).
4. No custom `axiom` declarations in project sources.
5. Semantic audit of theorem statements against the case writeups.
6. `CASE_INDEX.md` matches the executable identifiers.
7. `README.md` matches the repository layout and pins.
8. Final full `lake build` after the last code change.
