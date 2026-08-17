/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Filter

/-!
# Missing, hidden, and unnecessary assumptions

These cases concern hypotheses that are omitted, smuggled in as typeclasses,
or added without changing the intended strength in the correct direction.
-/

/-!
## CASE-13 — Division missing a nonzero hypothesis

### Natural-language intent
Multiplying a quotient by the denominator recovers the numerator.

### Candidate formalization
```
theorem div_mul_self : ∀ a b : ℝ, a / b * b = a
```

### Verdict
Reject. The identity fails at `b = 0`.

### Defect classification
Missing nonzero hypothesis / division.

### Why it is wrong or risky
In Lean, `a / 0 = 0`, so the candidate becomes `0 = a`.

### Counterexample / diagnostic
`1 / 0 * 0 = 0 ≠ 1`.

### Corrected Lean statement
`∀ a b : ℝ, b ≠ 0 → a / b * b = a`

### Faithfulness justification
This is the field cancellation law for division.

### Reviewer note
Do not “repair” the candidate by changing the conclusion to `a / b * b = 0`
when `b = 0`. That describes Lean’s totalization, not the intended identity.
-/

theorem case13_div_zero_counterexample : (1 : ℝ) / 0 * 0 ≠ 1 := by
  simp

theorem case13_div_mul_cancel {a b : ℝ} (hb : b ≠ 0) : a / b * b = a :=
  div_mul_cancel₀ a hb

/-!
## CASE-14 — Inequality and multiplication without positivity

### Natural-language intent
Multiplying an inequality by `c` preserves the inequality.

### Candidate formalization
```
theorem mul_le_mul_right' : ∀ a b c : ℝ, a ≤ b → a * c ≤ b * c
```

### Verdict
Reject. The direction reverses when `c` is negative.

### Defect classification
Missing positivity hypothesis / inequalities.

### Why it is wrong or risky
Ordered rings distinguish `c ≥ 0` from `c ≤ 0`. Omitting the sign is a
standard candidate-statement error.

### Counterexample / diagnostic
`1 ≤ 2` but `1 * (-1) ≰ 2 * (-1)`.

### Corrected Lean statement
`∀ a b c : ℝ, 0 ≤ c → a ≤ b → a * c ≤ b * c`

### Faithfulness justification
This is the covariant monotonicity of multiplication by a nonnegative scalar.

### Reviewer note
A second correct theorem exists for `c ≤ 0` with the inequality reversed.
Emitting only one of them without the sign hypothesis is still incorrect.
-/

theorem case14_mul_le_neg_counterexample :
    ¬ ∀ a b c : ℝ, a ≤ b → a * c ≤ b * c := by
  intro h
  have := h 1 2 (-1) (by norm_num)
  norm_num at this

theorem case14_mul_le_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right hab hc

/-!
## CASE-15 — Cancellation missing a nonzero hypothesis

### Natural-language intent
If `a * c = b * c` then `a = b`.

### Candidate formalization
```
theorem cancel_right : ∀ a b c : ℝ, a * c = b * c → a = b
```

### Verdict
Reject. Cancellation requires `c ≠ 0`.

### Defect classification
Missing nonzero hypothesis / equality.

### Why it is wrong or risky
Every pair satisfies `a * 0 = b * 0`. The candidate would imply `a = b` for
all reals.

### Counterexample / diagnostic
`1 * 0 = 2 * 0` but `1 ≠ 2`.

### Corrected Lean statement
`∀ a b c : ℝ, c ≠ 0 → a * c = b * c → a = b`

### Faithfulness justification
This is right cancellation in a domain / group-with-zero.

### Reviewer note
The same hole appears for addition only in degenerate structures; for
multiplication it is the ordinary zero-divisor issue.
-/

theorem case15_cancel_zero_counterexample : ¬ ∀ a b c : ℝ, a * c = b * c → a = b := by
  intro h
  have := h 1 2 0 (by simp)
  exact (by norm_num : (1 : ℝ) ≠ 2) this

theorem case15_mul_right_cancel {a b c : ℝ} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b :=
  mul_right_cancel₀ hc h

/-!
## CASE-16 — Multiplicative inverse without invertibility

### Natural-language intent
Every real has a multiplicative inverse.

### Candidate formalization
```
theorem all_reals_invertible : ∀ x : ℝ, x * x⁻¹ = 1
```

### Verdict
Reject. Zero is not invertible, and Lean sets `0⁻¹ = 0`.

### Defect classification
Missing invertibility / hidden totalization of `⁻¹`.

### Why it is wrong or risky
The candidate compiles as a type-correct statement and fails only at `0`.

### Counterexample / diagnostic
`0 * 0⁻¹ = 0 ≠ 1`.

### Corrected Lean statement
`∀ x : ℝ, x ≠ 0 → x * x⁻¹ = 1`

### Faithfulness justification
This is the field axiom for inverses.

### Reviewer note
Treat `⁻¹` as a total function whose mathematical meaning is conditional.
-/

theorem case16_zero_inv_counterexample : (0 : ℝ) * (0 : ℝ)⁻¹ ≠ 1 := by
  simp

theorem case16_mul_inv_cancel {x : ℝ} (hx : x ≠ 0) : x * x⁻¹ = 1 :=
  mul_inv_cancel₀ hx

/-!
## CASE-17 — Hidden commutativity typeclass

### Natural-language intent
Group multiplication is commutative.

### Candidate formalization
```
theorem groups_commute : ∀ {G : Type*} [Group G] (a b : G), a * b = b * a
```

### Verdict
Reject. Commutativity is the `CommGroup` axiom, not a `Group` theorem.

### Defect classification
Hidden typeclass assumption.

### Why it is wrong or risky
The candidate looks like a general group identity. It is true precisely when
the instance supplies commutativity.

### Counterexample / diagnostic
`!![1, 1; 0, 1] * !![1, 0; 1, 1]` differs from the swapped product in
`Matrix (Fin 2) (Fin 2) ℤ`.

### Corrected Lean statement
`∀ {G : Type*} [CommGroup G] (a b : G), a * b = b * a`

### Faithfulness justification
The repaired theorem is `mul_comm`, which is the content of commutativity.

### Reviewer note
Watch for `Group` versus `CommGroup`, `Ring` versus `CommRing`, and
`Monoid` versus `CommMonoid`.
-/

theorem case17_matrix_not_comm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp at this

theorem case17_comm_group_mul_comm {G : Type*} [CommGroup G] (a b : G) :
    a * b = b * a :=
  mul_comm a b

/-!
## CASE-18 — Hidden finiteness for injectivity implying surjectivity

### Natural-language intent
An injective endofunction is surjective.

### Candidate formalization
```
theorem inj_imp_surj : ∀ {α : Type*} (f : α → α), Function.Injective f → Function.Surjective f
```

### Verdict
Reject on an arbitrary type. The implication needs a finite domain.

### Defect classification
Hidden typeclass / finite versus infinite domain.

### Why it is wrong or risky
The statement is a standard finite-set fact. On `ℕ` it is false.

### Counterexample / diagnostic
`Nat.succ` is injective and misses `0`.

### Corrected Lean statement
`∀ {α : Type*} [Finite α] (f : α → α), Function.Injective f ↔ Function.Surjective f`

### Faithfulness justification
Finiteness is the missing hypothesis that makes the pigeonhole argument work.

### Reviewer note
The same hidden `[Finite α]` appears in “injective iff bijective” slogans.
-/

theorem case18_succ_injective : Function.Injective Nat.succ :=
  Nat.succ_injective

theorem case18_succ_not_surjective : ¬ Function.Surjective Nat.succ := by
  intro h
  obtain ⟨n, hn⟩ := h 0
  exact Nat.succ_ne_zero n hn

theorem case18_not_inj_imp_surj :
    ¬ ∀ (α : Type) (f : α → α), Function.Injective f → Function.Surjective f := by
  intro h
  exact case18_succ_not_surjective (h ℕ Nat.succ Nat.succ_injective)

theorem case18_finite_inj_iff_surj {α : Type*} [Finite α] (f : α → α) :
    Function.Injective f ↔ Function.Surjective f :=
  Finite.injective_iff_surjective

/-!
## CASE-19 — Unnecessary positivity for squares

### Natural-language intent
Squares of real numbers are nonnegative.

### Candidate formalization
```
theorem sq_nonneg_pos : ∀ x : ℝ, 0 < x → 0 ≤ x ^ 2
```

### Verdict
The candidate is true but unnecessarily restricted.

### Defect classification
Unnecessary assumption / over-strong hypothesis.

### Why it is wrong or risky
The extra `0 < x` excludes `x = 0` and all negative inputs, where the
conclusion still holds. The candidate is weaker than the intended theorem.

### Counterexample / diagnostic
`(-3) ^ 2 = 9 ≥ 0` and `0 ^ 2 = 0`.

### Corrected Lean statement
`∀ x : ℝ, 0 ≤ x ^ 2`

### Faithfulness justification
Removing an unused hypothesis *strengthens* the theorem toward the intent.
This is the opposite of weakening a conclusion to make a proof easier.

### Reviewer note
Unnecessary hypotheses are still a review defect even when the proof is valid.
-/

theorem case19_neg_square : (0 : ℝ) ≤ (-3 : ℝ) ^ 2 := by
  norm_num

theorem case19_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 :=
  sq_nonneg x

/-!
## CASE-20 — Uniqueness of limits without `NeBot`

### Natural-language intent
Limits in `ℝ` are unique.

### Candidate formalization
```
theorem unique_limit {f : α → ℝ} {l : Filter α} {a b : ℝ}
    (ha : Tendsto f l (nhds a)) (hb : Tendsto f l (nhds b)) : a = b
```
with no `[l.NeBot]` hypothesis.

### Verdict
Reject. Uniqueness requires a nontrivial filter.

### Defect classification
Missing filter hypothesis / hidden vacuity.

### Why it is wrong or risky
`Tendsto f ⊥ (nhds a)` holds for every `a`, because every set is in `⊥`.

### Counterexample / diagnostic
The zero function tends to both `0` and `1` along `⊥`.

### Corrected Lean statement
`Tendsto f l (nhds a) → Tendsto f l (nhds b) → a = b` under `[l.NeBot]`.

### Faithfulness justification
`tendsto_nhds_unique` is the canonical unique-limit theorem on Hausdorff spaces.

### Reviewer note
The same vacuity appears for the empty domain: every function on `Empty`
tends to every point.
-/

theorem case20_bot_tends_everywhere (a : ℝ) :
    Tendsto (fun _ : ℕ => (0 : ℝ)) ⊥ (nhds a) :=
  tendsto_bot

theorem case20_limit_not_unique_along_bot :
    Tendsto (fun _ : ℕ => (0 : ℝ)) ⊥ (nhds (0 : ℝ)) ∧
      Tendsto (fun _ : ℕ => (0 : ℝ)) ⊥ (nhds (1 : ℝ)) ∧
      (0 : ℝ) ≠ 1 :=
  ⟨tendsto_bot, tendsto_bot, by norm_num⟩

theorem case20_tendsto_nhds_unique {α : Type*} {f : α → ℝ} {l : Filter α}
    [l.NeBot] {a b : ℝ}
    (ha : Tendsto f l (nhds a)) (hb : Tendsto f l (nhds b)) : a = b :=
  tendsto_nhds_unique ha hb
