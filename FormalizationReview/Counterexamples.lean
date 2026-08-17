/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Counterexample-guided repair

Each case here starts from a plausible candidate statement, exhibits a concrete
counterexample, and repairs the statement without weakening the intended claim.
-/

/-!
## CASE-27 — Square map not injective on the reals

### Natural-language intent
The function `x ↦ x ^ 2` is injective.

### Candidate formalization
```
theorem sq_injective : Function.Injective (fun x : ℝ => x ^ 2)
```

### Verdict
Reject on `ℝ`. Repair by restricting to the nonnegative reals.

### Defect classification
Injectivity / counterexample-guided repair.

### Why it is wrong or risky
Squares identify `x` with `-x`.

### Counterexample / diagnostic
`(-1) ^ 2 = 1 ^ 2` and `-1 ≠ 1`.

### Corrected Lean statement
`Set.InjOn (fun x : ℝ => x ^ 2) {x | 0 ≤ x}`

### Faithfulness justification
Nonnegative restriction is the standard real-analytic repair. It does not
change the intended meaning “squares determine the root” once the domain is
the principal branch.

### Reviewer note
Do not repair by changing the codomain or by claiming injectivity after
composing with `abs` without stating that change.
-/

theorem case27_sq_not_injective : ¬ Function.Injective (fun x : ℝ => x ^ 2) := by
  intro h
  have := h (by norm_num : (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2)
  exact (by norm_num : (-1 : ℝ) ≠ 1) this

theorem case27_sq_injOn_nonneg : Set.InjOn (fun x : ℝ => x ^ 2) {x : ℝ | 0 ≤ x} := by
  intro x hx y hy hxy
  exact (sq_eq_sq₀ hx hy).mp hxy

/-!
## CASE-28 — Square map not surjective on the reals

### Natural-language intent
Every real is a square.

### Candidate formalization
```
theorem sq_surjective : Function.Surjective (fun x : ℝ => x ^ 2)
```

### Verdict
Reject. Negative numbers are not real squares.

### Defect classification
Surjectivity / incorrect codomain.

### Why it is wrong or risky
The candidate is true on `[0, ∞)` and false on `ℝ`.

### Counterexample / diagnostic
`-1` is not a square.

### Corrected Lean statement
`Function.Surjective (fun x : {x : ℝ // 0 ≤ x} => ⟨x.1 ^ 2, sq_nonneg _⟩)`
is true, equivalently every nonnegative real is a square.

### Faithfulness justification
The repaired existence statement uses `√` on the nonnegative ray.

### Reviewer note
Surjectivity failures are often domain/codomain mismatches rather than
algebraic mistakes.
-/

theorem case28_neg_one_not_square : ¬ ∃ x : ℝ, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  have : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

theorem case28_sq_not_surjective : ¬ Function.Surjective (fun x : ℝ => x ^ 2) := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  exact case28_neg_one_not_square ⟨x, hx⟩

theorem case28_every_nonneg_is_square {y : ℝ} (hy : 0 ≤ y) : ∃ x : ℝ, x ^ 2 = y :=
  ⟨√y, Real.sq_sqrt hy⟩

/-!
## CASE-29 — Union versus intersection membership

### Natural-language intent
Membership in a union means membership in at least one factor.

### Candidate formalization
```
theorem mem_union_imp_left {α : Type*} (A B : Set α) (x : α) :
    x ∈ A ∪ B → x ∈ A
```

### Verdict
Reject. Union is disjunction, not a projection to the left factor.

### Defect classification
Sets and membership / logical connective.

### Why it is wrong or risky
The candidate confuses `∪` with `∩`, or treats union as a pair of
simultaneous memberships.

### Counterexample / diagnostic
`1 ∈ ({0} ∪ {1})` but `1 ∉ {0}`.

### Corrected Lean statement
`x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B`

### Faithfulness justification
This is the defining characterization of union.

### Reviewer note
The dual error `x ∈ A ∩ B → x ∈ A ∨ x ∈ B` is true but under-strong.
-/

theorem case29_union_not_left :
    ¬ ∀ A B : Set ℕ, ∀ x, x ∈ A ∪ B → x ∈ A := by
  intro h
  have : (1 : ℕ) ∈ ({0} : Set ℕ) := h {0} {1} 1 (by simp)
  simp at this

theorem case29_mem_union_iff {α : Type*} (A B : Set α) (x : α) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  Set.mem_union x A B

/-!
## CASE-30 — Missing cross term in `(a + b) ^ 2`

### Natural-language intent
The binomial expansion of a square.

### Candidate formalization
```
theorem add_sq_wrong (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + b ^ 2
```

### Verdict
Reject. The cross term `2 * a * b` is missing.

### Defect classification
Algebra / equality.

### Why it is wrong or risky
The candidate is the freshman-dream identity, true in characteristic two
and false over `ℝ`.

### Counterexample / diagnostic
`(1 + 1) ^ 2 = 4 ≠ 2 = 1 ^ 2 + 1 ^ 2`.

### Corrected Lean statement
`(a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2`

### Faithfulness justification
This is `add_sq`.

### Reviewer note
Do not repair by assuming `a * b = 0`. That is a different theorem.
-/

theorem case30_add_sq_counterexample : ¬ ∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  intro h
  have := h 1 1
  norm_num at this

theorem case30_add_sq (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 :=
  add_sq a b

/-!
## CASE-31 — A step function is not continuous

### Natural-language intent
Every real function is continuous, or specifically the Heaviside step is
continuous at `0`.

### Candidate formalization
```
theorem all_fns_continuous : ∀ f : ℝ → ℝ, Continuous f
```

### Verdict
Reject. Continuity is a nontrivial regularity condition.

### Defect classification
Continuity / functions.

### Why it is wrong or risky
The candidate treats `Continuous` as automatic from having type `ℝ → ℝ`.

### Counterexample / diagnostic
The step `fun x => if x < 0 then 0 else 1` fails `ContinuousAt` at `0`.

### Corrected Lean statement
That step is discontinuous at `0`, while `id` is continuous.

### Faithfulness justification
The repaired pair separates a true continuity theorem from a false slogan.

### Reviewer note
Pointwise `if` definitions are a frequent source of unstated continuity claims.
-/

noncomputable def stepFn (x : ℝ) : ℝ := if x < 0 then 0 else 1

theorem case31_step_not_continuousAt_zero : ¬ ContinuousAt stepFn 0 := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, δpos, hδ⟩ := h (1 / 2) (by norm_num)
  have hx : dist (-(δ / 2)) (0 : ℝ) < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos δpos)]
    linarith
  have hneg : -(δ / 2) < 0 := neg_lt_zero.mpr (half_pos δpos)
  have hval := hδ hx
  have : dist (stepFn (-(δ / 2))) (stepFn 0) = 1 := by
    simp [stepFn, hneg, dist_eq_norm]
  have : (1 : ℝ) < 1 / 2 := by
    simpa [this] using hval
  norm_num at this

theorem case31_not_all_continuous : ¬ ∀ f : ℝ → ℝ, Continuous f := by
  intro h
  exact case31_step_not_continuousAt_zero (h stepFn).continuousAt

theorem case31_id_continuous : Continuous (id : ℝ → ℝ) :=
  continuous_id

/-!
## CASE-32 — Absolute-value inequality characterization

### Natural-language intent
`|x| < a` means `x` lies strictly between `-a` and `a`.

### Candidate formalization
```
theorem abs_lt_right (x a : ℝ) : |x| < a ↔ x < a
```

### Verdict
Reject. The right-hand side omits the lower bound.

### Defect classification
Inequalities / logical equivalence.

### Why it is wrong or risky
`x < a` allows large negative `x` whose absolute value exceeds `a`.

### Counterexample / diagnostic
`|-3| < 2` is false while `-3 < 2` is true.

### Corrected Lean statement
`|x| < a ↔ -a < x ∧ x < a`

### Faithfulness justification
This is `abs_lt`.

### Reviewer note
The one-sided implication `|x| < a → x < a` is true and under-strong.
-/

theorem case32_abs_lt_not_right : ¬ ∀ x a : ℝ, |x| < a ↔ x < a := by
  intro h
  have := (h (-3) 2).2 (by norm_num)
  norm_num at this

theorem case32_abs_lt (x a : ℝ) : |x| < a ↔ -a < x ∧ x < a :=
  abs_lt
