/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Additional reviewer cases

These cases cover composition of functions, pointwise versus global
continuity, empty-set vacuity, and strict versus non-strict inequality.
-/

/-!
## CASE-37 — Injectivity of a composition

### Natural-language intent
If `f ∘ g` is injective then `f` is injective.

### Candidate formalization
```
theorem inj_comp_left {α β γ : Type*} (f : β → γ) (g : α → β) :
    Function.Injective (f ∘ g) → Function.Injective f
```

### Verdict
Reject. Injectivity of a composition implies injectivity of `g`, not of `f`.

### Defect classification
Functions / injectivity / implication direction.

### Why it is wrong or risky
A non-injective `f` can become injective after composition with a `g` that
avoids the colliding inputs.

### Counterexample / diagnostic
`g n = 2 * n` and `f n = n / 2` on `Nat`: `f ∘ g` is the identity, `f` is not
injective.

### Corrected Lean statement
`Function.Injective (f ∘ g) → Function.Injective g`

### Faithfulness justification
This is the standard cancellation of injectivity on the right factor.

### Reviewer note
The dual surjectivity fact goes the other way: `Surjective (f ∘ g)` implies
`Surjective f`.
-/

theorem case37_inj_comp_not_left :
    ¬ (∀ (f g : Nat → Nat), Function.Injective (f ∘ g) → Function.Injective f) := by
  intro h
  have hf : Function.Injective ((fun n : Nat => n / 2) ∘ fun n => 2 * n) := by
    intro a b hab
    simp at hab
    exact hab
  have hinj := h (fun n => n / 2) (fun n => 2 * n) hf
  have : (0 : Nat) / 2 = 1 / 2 := by norm_num
  exact Nat.zero_ne_one (hinj this)

theorem case37_inj_comp_right {α β γ : Type*} {f : β → γ} {g : α → β}
    (h : Function.Injective (f ∘ g)) : Function.Injective g :=
  h.of_comp

/-!
## CASE-38 — Continuous versus ContinuousAt

### Natural-language intent
A function that is continuous at one point is continuous.

### Candidate formalization
```
theorem continuousAt_imp_continuous (f : Real → Real) (a : Real) :
    ContinuousAt f a → Continuous f
```

### Verdict
Reject. Pointwise continuity does not imply global continuity.

### Defect classification
Continuity / missing domain / implication direction.

### Why it is wrong or risky
`Continuous f` is `∀ x, ContinuousAt f x`. One point is not enough.

### Counterexample / diagnostic
The spike `fun x => if x = 0 then 0 else 1` is continuous at `1` and
discontinuous at `0`.

### Corrected Lean statement
`Continuous f ↔ ∀ x, ContinuousAt f x`

### Faithfulness justification
This is `continuous_iff_continuousAt`.

### Reviewer note
Generated proofs often prove `ContinuousAt` at a convenient point and then
change the statement to `Continuous`.
-/

noncomputable def spike (x : Real) : Real := if x = 0 then 0 else 1

theorem case38_spike_continuousAt_one : ContinuousAt spike 1 := by
  rw [Metric.continuousAt_iff]
  intro ε εpos
  refine ⟨(1 / 2 : Real), by norm_num, ?_⟩
  intro x hx
  have hxne : x ≠ 0 := by
    intro hx0
    simp [hx0, dist_eq_norm] at hx
    norm_num at hx
  have hx1 : spike x = 1 := by simp [spike, hxne]
  have h1 : spike 1 = 1 := by simp [spike]
  simpa [hx1, h1, dist_self] using εpos

theorem case38_spike_not_continuousAt_zero : ¬ ContinuousAt spike 0 := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, δpos, hδ⟩ := h (1 / 2) (by norm_num)
  have hx : dist (δ / 2) (0 : Real) < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos δpos)]
    linarith
  have hne : (δ / 2 : Real) ≠ 0 := ne_of_gt (half_pos δpos)
  have hval := hδ hx
  have : dist (spike (δ / 2)) (spike 0) = 1 := by
    simp [spike, hne, dist_eq_norm]
  have : (1 : Real) < 1 / 2 := by
    simpa [this] using hval
  norm_num at this

theorem case38_not_continuousAt_imp_continuous :
    ¬ (∀ (f : Real → Real) (a : Real), ContinuousAt f a → Continuous f) := by
  intro h
  exact case38_spike_not_continuousAt_zero ((h spike 1 case38_spike_continuousAt_one).continuousAt)

theorem case38_continuous_iff_continuousAt (f : Real → Real) :
    Continuous f ↔ ∀ x, ContinuousAt f x :=
  continuous_iff_continuousAt

/-!
## CASE-39 — Empty-set vacuity for membership

### Natural-language intent
Every element of the empty set of naturals is even, therefore the empty set
consists of even numbers in a contentful sense.

### Candidate formalization
```
theorem empty_all_even : ∀ n ∈ (∅ : Set Nat), Even n
```

### Verdict
The candidate is true, and so is the same statement with `Odd`. Vacuity is
the defect if the text treats the empty set as a source of examples.

### Defect classification
Vacuous truth / sets and membership.

### Why it is wrong or risky
Both `Even` and `Odd` hold universally on `∅`. No elementwise property of
empty membership can be used as evidence.

### Counterexample / diagnostic
`∀ n ∈ ∅, Odd n` is also true, and `∅` has no even (or odd) witnesses.

### Corrected Lean statement
`¬ ∃ n : Nat, n ∈ (∅ : Set Nat)`, or `∅ = {n | Even n} ∩ {n | Odd n}`.

### Faithfulness justification
The emptiness statement is the actual content. The universal property
statements are both true and uninformative.

### Reviewer note
Empty intersections, empty products, and empty indices are the same pattern.
-/

theorem case39_empty_all_even : ∀ n ∈ (∅ : Set Nat), Even n := by
  intro n hn
  exact ((Set.mem_empty_iff_false n).mp hn).elim

theorem case39_empty_all_odd : ∀ n ∈ (∅ : Set Nat), Odd n := by
  intro n hn
  exact ((Set.mem_empty_iff_false n).mp hn).elim

theorem case39_empty_has_no_mem : ¬ ∃ n : Nat, n ∈ (∅ : Set Nat) := by
  rintro ⟨n, hn⟩
  exact (Set.mem_empty_iff_false n).mp hn

/-!
## CASE-40 — Strict versus non-strict inequality

### Natural-language intent
`a < b` if and only if `a ≤ b`.

### Candidate formalization
```
theorem lt_iff_le (a b : Real) : a < b ↔ a ≤ b
```

### Verdict
Reject. The two relations differ on the diagonal.

### Defect classification
Inequalities / iff versus implication.

### Why it is wrong or risky
`a ≤ b → a < b` fails when `a = b`. The converse is true and under-strong.

### Counterexample / diagnostic
`0 ≤ 0` holds and `0 < 0` does not.

### Corrected Lean statement
`a < b ↔ a ≤ b ∧ a ≠ b`

### Faithfulness justification
This is `lt_iff_le_and_ne`.

### Reviewer note
Generated analysis statements often replace `<` by `≤` "to be safe". That
changes open versus closed sets and strict monotonicity.
-/

theorem case40_not_lt_iff_le : ¬ (∀ a b : Real, a < b ↔ a ≤ b) := by
  intro h
  have := (h 0 0).2 le_rfl
  exact lt_irrefl (0 : Real) this

theorem case40_lt_iff_le_and_ne (a b : Real) : a < b ↔ a ≤ b ∧ a ≠ b :=
  lt_iff_le_and_ne
