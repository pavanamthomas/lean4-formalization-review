/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Logical structure, strength, and equivalence

These cases concern implication direction, `Iff` versus implication,
over-strong and under-strong formalizations, and mistaken De Morgan duals.
-/

/-!
## CASE-21 — Reversed implication: continuity versus boundedness

### Natural-language intent
A continuous real function on a closed bounded interval is bounded.

### Candidate formalization
```
theorem continuous_implies_bounded (f : ℝ → ℝ) :
    Continuous f → ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M
```

### Verdict
Reject. Global continuity does not imply global boundedness.

### Defect classification
Implication direction / missing compactness / over-strong domain.

### Why it is wrong or risky
The candidate drops the compact domain and asserts a false global theorem.
The converse “bounded implies continuous” is also false.

### Counterexample / diagnostic
The identity is continuous and unbounded.

### Corrected Lean statement
A function continuous on `Set.Icc a b` is bounded on that interval.

### Faithfulness justification
The repaired theorem is the standard extreme-value / compactness argument.

### Reviewer note
If the source text said “continuous functions are bounded”, the missing
domain is the defect, not the proof of a weaker local statement.
-/

theorem case21_id_continuous : Continuous (id : ℝ → ℝ) :=
  continuous_id

theorem case21_id_unbounded : ¬ ∃ M : ℝ, ∀ x : ℝ, |x| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have : (n : ℝ) ≤ M := (le_abs_self (n : ℝ)).trans (hM n)
  exact lt_irrefl _ (this.trans_lt hn)

theorem case21_not_continuous_implies_bounded :
    ¬ ∀ f : ℝ → ℝ, Continuous f → ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
  intro h
  exact case21_id_unbounded (h id continuous_id)

theorem case21_continuousOn_Icc_bounded {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨M, ?_⟩
  intro x hx
  simpa [Real.norm_eq_abs] using hM x hx

/-!
## CASE-22 — Iff versus implication for squares

### Natural-language intent
`x ^ 2 = y ^ 2` if and only if `x = y` or `x = -y`.

### Candidate formalization
```
theorem sq_eq_imp : ∀ x y : ℝ, x ^ 2 = y ^ 2 → x = y
```
or the converse-only form `x = y → x ^ 2 = y ^ 2`.

### Verdict
Reject the one-directional collapse. The implication `x = y → x ^ 2 = y ^ 2`
is true but weaker than the intended characterization.

### Defect classification
Iff versus implication / equality.

### Why it is wrong or risky
Dropping the negative branch makes a false `→` uniqueness claim. Keeping only
the easy direction produces a true but unfaithful theorem.

### Counterexample / diagnostic
`(-3) ^ 2 = 3 ^ 2` and `-3 ≠ 3`.

### Corrected Lean statement
`∀ x y : ℝ, x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y`

### Faithfulness justification
This is the standard difference-of-squares characterization.

### Reviewer note
`congrArg` always gives the easy direction. Faithfulness requires the converse.
-/

theorem case22_neg_sq_eq : (-3 : ℝ) ^ 2 = (3 : ℝ) ^ 2 ∧ (-3 : ℝ) ≠ 3 := by
  norm_num

theorem case22_not_sq_eq_imp_eq : ¬ ∀ x y : ℝ, x ^ 2 = y ^ 2 → x = y := by
  intro h
  have := h (-3) 3 (by norm_num)
  exact (by norm_num : (-3 : ℝ) ≠ 3) this

theorem case22_sq_eq_iff (x y : ℝ) : x ^ 2 = y ^ 2 ↔ x = y ∨ x = -y :=
  sq_eq_sq_iff_eq_or_eq_neg

/-!
## CASE-23 — Over-strong square-root identity

### Natural-language intent
`√(x ^ 2) = |x|` for every real `x`.

### Candidate formalization
```
theorem sqrt_sq_pos : ∀ x : ℝ, 0 < x → √(x ^ 2) = x
```

### Verdict
The candidate is true but over-restricted and under-conclusive.

### Defect classification
Over-strong formalization / missing absolute value.

### Why it is wrong or risky
The hypothesis `0 < x` drops `x = 0` and all negative inputs. The conclusion
`= x` is wrong for negatives; the faithful conclusion uses `|x|`.

### Counterexample / diagnostic
`√((-2) ^ 2) = 2 = |-2| ≠ -2`.

### Corrected Lean statement
`∀ x : ℝ, √(x ^ 2) = |x|`

### Faithfulness justification
`Real.sqrt_sq_eq_abs` is the identity matching the verbal claim.

### Reviewer note
Do not keep `0 < x` merely because it makes `√(x ^ 2) = x` easy to prove.
-/

theorem case23_sqrt_sq_neg : √((-2 : ℝ) ^ 2) = 2 ∧ √((-2 : ℝ) ^ 2) ≠ -2 := by
  rw [Real.sqrt_sq_eq_abs]
  norm_num

theorem case23_sqrt_sq_eq_abs (x : ℝ) : √(x ^ 2) = |x| :=
  Real.sqrt_sq_eq_abs x

/-!
## CASE-24 — Under-strong infinitude of primes

### Natural-language intent
There are infinitely many prime numbers.

### Candidate formalization
```
theorem exists_prime : ∃ p : ℕ, Nat.Prime p
```

### Verdict
The candidate is true but much weaker than the intent.

### Defect classification
Under-strong formalization / existential weakening.

### Why it is wrong or risky
Existence of a single prime is compatible with there being only finitely many.
A green compile of `Nat.prime_two` does not formalize Euclid’s theorem.

### Counterexample / diagnostic
The candidate is implied by `Nat.prime_two` alone.

### Corrected Lean statement
`∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p`

### Faithfulness justification
This is `Nat.exists_infinite_primes`, the standard infinitude statement.

### Reviewer note
Under-strength is a faithfulness failure even when every lemma used is correct.
-/

theorem case24_exists_prime : ∃ p : ℕ, Nat.Prime p :=
  ⟨2, Nat.prime_two⟩

theorem case24_infinite_primes (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes n

/-!
## CASE-25 — De Morgan dual of a universal quantifier

### Natural-language intent
It is not the case that every natural number is even.

### Candidate formalization
```
theorem not_all_even_iff_all_odd :
    (¬ ∀ n : ℕ, Even n) ↔ (∀ n : ℕ, ¬ Even n)
```

### Verdict
Reject. The right-hand side says every natural is odd.

### Defect classification
Logical equivalence / quantifier dual.

### Why it is wrong or risky
`¬ ∀ x, P x` is `∃ x, ¬ P x`, not `∀ x, ¬ P x`.

### Counterexample / diagnostic
The left side is true (`1` is odd). The right side is false (`2` is even).

### Corrected Lean statement
`(¬ ∀ n : ℕ, Even n) ↔ (∃ n : ℕ, ¬ Even n)`

### Faithfulness justification
This is the standard quantifier De Morgan law.

### Reviewer note
The same swap turns “not continuous everywhere” into “continuous nowhere”.
-/

theorem case25_not_all_even : ¬ ∀ n : ℕ, Even n := by
  intro h
  have : Even 1 := h 1
  exact Nat.not_even_one this

theorem case25_not_all_odd : ¬ ∀ n : ℕ, ¬ Even n := by
  intro h
  exact h 2 even_two

theorem case25_not_forall_iff_exists_not {α : Type*} (P : α → Prop) :
    (¬ ∀ x, P x) ↔ (∃ x, ¬ P x) :=
  not_forall

/-!
## CASE-26 — Monotonicity missing its comparison hypothesis

### Natural-language intent
`f` is (nondecreasing) monotone.

### Candidate formalization
```
theorem monotone_wrong (f : ℝ → ℝ) : ∀ x y : ℝ, f x ≤ f y
```

### Verdict
Reject. The candidate says `f` is constant, not monotone.

### Defect classification
Missing assumption / accidentally stronger formalization.

### Why it is wrong or risky
Without `x ≤ y`, both `(x, y)` and `(y, x)` appear, forcing `f x = f y`.

### Counterexample / diagnostic
`id` is monotone and not constant, so it fails the candidate.

### Corrected Lean statement
`Monotone f`, i.e. `∀ x y, x ≤ y → f x ≤ f y`.

### Faithfulness justification
This is the definition of a nondecreasing function on a preorder.

### Reviewer note
The candidate is a common transcription of “`f(x) ≤ f(y)` for all `x, y`”
from texts that left `x ≤ y` implicit.
-/

theorem case26_candidate_implies_const {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, f x ≤ f y) (x y : ℝ) : f x = f y :=
  le_antisymm (hf x y) (hf y x)

theorem case26_id_not_candidate : ¬ ∀ x y : ℝ, id x ≤ id y := by
  intro h
  have := h 1 0
  norm_num at this

theorem case26_id_monotone : Monotone (id : ℝ → ℝ) :=
  monotone_id
