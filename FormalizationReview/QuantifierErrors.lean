/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Quantifier order, scope, existence, and vacuity

These cases isolate errors in the prefix of a statement: swapped `∀`/`∃`,
`∃` versus `∃!`, and universal claims that hold only because the hypothesis
is impossible.
-/

/-!
## CASE-08 — Archimedean quantifier order

### Natural-language intent
Every real number is bounded above by some integer.

### Candidate formalization
```
theorem uniform_int_bound : ∃ n : ℤ, ∀ x : ℝ, x < n
```

### Verdict
Reject. The candidate asserts one integer dominating every real.

### Defect classification
Quantifier-order error (`∃∀` instead of `∀∃`).

### Why it is wrong or risky
The Archimedean property is a pointwise bound. A uniform bound would say that
`ℝ` is bounded above, which it is not.

### Counterexample / diagnostic
For any candidate `n`, the real `n + 1` is not strictly less than `n`.

### Corrected Lean statement
`∀ x : ℝ, ∃ n : ℤ, x < n`

### Faithfulness justification
This is the standard Archimedean “exists an integer above `x`” statement.

### Reviewer note
The same swap appears in “every sequence is bounded” versus “the family of
all sequences shares a bound”.
-/

theorem case08_no_uniform_int_bound : ¬ ∃ n : ℤ, ∀ x : ℝ, x < n := by
  rintro ⟨n, hn⟩
  have := hn ((n : ℝ) + 1)
  linarith

theorem case08_archimedean_pointwise (x : ℝ) : ∃ n : ℤ, x < n :=
  exists_int_gt x

/-!
## CASE-09 — Epsilon-delta quantifier order

### Natural-language intent
`f` tends to `L` at `a` in the metric sense: for every `ε > 0` there is
`δ > 0` such that `dist x a < δ` implies `dist (f x) L < ε`.

### Candidate formalization
```
∃ δ > 0, ∀ ε > 0, ∀ x, dist x a < δ → dist (f x) L < ε
```

### Verdict
Reject. The candidate is strictly stronger: it forces `f` to be constantly
`L` on a neighbourhood of `a`.

### Defect classification
Quantifier-order error in a limit statement.

### Why it is wrong or risky
A single `δ` that works for every `ε` means that on `ball a δ` the oscillation
of `f` is smaller than every positive number, hence `f` equals `L` there.

### Counterexample / diagnostic
`id` tends to `0` at `0`, but it is not locally constant.

### Corrected Lean statement
The standard metric prefix `∀ ε > 0, ∃ δ > 0, ...`.

### Faithfulness justification
That prefix is the definition of `Tendsto f (𝓝 a) (𝓝 L)` in a metric space.

### Reviewer note
The swapped form is not meaningless. It is the statement that `f` is locally
constant with value `L`. Treat it as a different theorem, not a synonym.
-/

def MetricLimit (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, dist x a < δ → dist (f x) L < ε

def LocallyConstantLimit (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ x : ℝ, dist x a < δ → dist (f x) L < ε

theorem case09_id_tends_to_zero : MetricLimit id 0 0 := by
  intro ε εpos
  refine ⟨ε, εpos, ?_⟩
  intro x hx
  simpa [dist_eq_norm] using hx

theorem case09_id_not_locally_constant_at_zero : ¬ LocallyConstantLimit id 0 0 := by
  rintro ⟨δ, δpos, hδ⟩
  have hx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos δpos)]
    linarith
  have hne : ¬ dist (δ / 2) (0 : ℝ) < δ / 4 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos δpos)]
    linarith
  exact hne (hδ (δ / 4) (by linarith) (δ / 2) hx)

theorem case09_constant_is_locally_constant (c : ℝ) :
    LocallyConstantLimit (fun _ : ℝ => c) 0 c := by
  refine ⟨1, by norm_num, ?_⟩
  intro ε εpos x _
  simpa [dist_self] using εpos

/-!
## CASE-10 — Existence versus unique existence

### Natural-language intent
`4` has a real square root.

### Candidate formalization
```
theorem unique_sqrt_four : ∃! x : ℝ, x ^ 2 = 4
```

### Verdict
Reject. Uniqueness fails: both `2` and `-2` square to `4`.

### Defect classification
Uniqueness / over-strong existential.

### Why it is wrong or risky
`∃!` is existence plus uniqueness. Adding uniqueness is a different theorem
and is false on `ℝ`.

### Counterexample / diagnostic
`2 ^ 2 = 4` and `(-2) ^ 2 = 4` with `2 ≠ -2`.

### Corrected Lean statement
`∃ x : ℝ, x ^ 2 = 4`, or the faithful unique form
`∃! x : ℝ, 0 ≤ x ∧ x ^ 2 = 4`.

### Faithfulness justification
Plain existence matches the intent. The nonnegative unique-existence form is
the correct unique-root theorem, not a silent strengthening of the original.

### Reviewer note
Generated statements often insert `∃!` because textbooks say “the square root”.
In Lean, the canonical nonnegative root is `√4`, unique by construction.
-/

theorem case10_two_real_sqrts_of_four :
    (2 : ℝ) ^ 2 = 4 ∧ (-2 : ℝ) ^ 2 = 4 ∧ (2 : ℝ) ≠ -2 := by
  norm_num

theorem case10_not_unique_real_sqrt_four : ¬ ∃! x : ℝ, x ^ 2 = 4 := by
  intro h
  obtain ⟨x, _hx, huniq⟩ := h
  have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
  have hneg : (-2 : ℝ) ^ 2 = 4 := by norm_num
  have hx2 : x = 2 := (huniq 2 h2).symm
  have hxneg : x = -2 := (huniq (-2) hneg).symm
  exact (by norm_num : (2 : ℝ) ≠ -2) (hx2.symm.trans hxneg)

theorem case10_exists_real_sqrt_four : ∃ x : ℝ, x ^ 2 = 4 :=
  ⟨2, by norm_num⟩

theorem case10_unique_nonneg_sqrt_four : ∃! x : ℝ, 0 ≤ x ∧ x ^ 2 = 4 := by
  refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  have : y ^ 2 = (2 : ℝ) ^ 2 := by
    rw [hy]
    norm_num
  exact (sq_eq_sq₀ hy0 (by norm_num : (0 : ℝ) ≤ 2)).mp this

/-!
## CASE-11 — Vacuous truth on an empty hypothesis

### Natural-language intent
A contentful claim about “natural numbers less than zero”.

### Candidate formalization
```
theorem all_neg_nats_eq_thirty_seven : ∀ n : ℕ, n < 0 → n = 37
```

### Verdict
The candidate compiles and is true, but it is vacuously true. It does not
support any conclusion about a concrete natural number.

### Defect classification
Vacuous truth / hidden empty domain.

### Why it is wrong or risky
A successful compile does not confirm a numeric claim if no natural satisfies
the hypothesis `n < 0`.

### Counterexample / diagnostic
`¬ ∃ n : ℕ, n < 0`. The same implication is false on `ℤ`.

### Corrected Lean statement
If the intent was emptiness: `¬ ∃ n : ℕ, n < 0`.
If the intent was a claim about negative integers: the `ℤ` form, which is false.

### Faithfulness justification
Vacuity is a feature of the empty hypothesis, not evidence for the consequent.

### Reviewer note
Any predicate `P` satisfies `∀ n : ℕ, n < 0 → P n`. Replacing `37` by
`n = n + 1` leaves the candidate true.
-/

theorem case11_vacuous_neg_nat (n : ℕ) (hn : n < 0) : n = 37 :=
  (Nat.not_lt_zero n hn).elim

theorem case11_no_neg_nat : ¬ ∃ n : ℕ, n < 0 := by
  rintro ⟨n, hn⟩
  exact Nat.not_lt_zero n hn

theorem case11_not_vacuous_on_int : ¬ ∀ n : ℤ, n < 0 → n = 37 := by
  intro h
  have := h (-1) (by norm_num)
  exact (by decide : ¬ (-1 : ℤ) = 37) this

/-!
## CASE-12 — Pointwise versus uniform boundedness

### Natural-language intent
The sequence `n ↦ n` of real numbers is bounded.

### Candidate formalization
```
theorem pointwise_bound : ∀ n : ℕ, ∃ M : ℝ, |(n : ℝ)| ≤ M
```

### Verdict
Reject. The candidate is true of every real sequence and does not express
boundedness of the sequence.

### Defect classification
Quantifier-scope error (`∀∃` instead of `∃∀`).

### Why it is wrong or risky
A bound that depends on `n` is just “each term is a real number”. Boundedness
requires one `M` working for all indices.

### Counterexample / diagnostic
The candidate holds for `n ↦ n`, while `∃ M, ∀ n, |n| ≤ M` does not.

### Corrected Lean statement
`¬ ∃ M : ℝ, ∀ n : ℕ, |(n : ℝ)| ≤ M`

### Faithfulness justification
The negation of the uniform statement is the correct formalization of
“the sequence of naturals is unbounded”.

### Reviewer note
The same scope error appears in pointwise versus uniform continuity.
-/

theorem case12_pointwise_bound (n : ℕ) : ∃ M : ℝ, |(n : ℝ)| ≤ M :=
  ⟨|(n : ℝ)|, le_rfl⟩

theorem case12_nats_unbounded : ¬ ∃ M : ℝ, ∀ n : ℕ, |(n : ℝ)| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have : (n : ℝ) ≤ M := (le_abs_self (n : ℝ)).trans (hM n)
  exact lt_irrefl _ (this.trans_lt hn)
