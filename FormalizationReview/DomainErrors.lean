/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Domain, type, and coercion errors

Cases in this file diagnose formalizations that compile, or almost compile,
while quantifying over the wrong carrier: `ℕ` versus `ℤ` versus `ℚ` versus `ℝ`,
truncated subtraction, integer division, or an infinite domain treated as finite.
-/

/-!
## CASE-01 — Natural-number square roots

### Natural-language intent
Every natural number has a real square root.

### Candidate formalization
```
theorem every_nat_has_nat_sqrt : ∀ n : ℕ, ∃ m : ℕ, m * m = n
```

### Verdict
Reject. The candidate asks for a *natural* square root.

### Defect classification
Incorrect domain / type (`ℕ` instead of `ℝ`).

### Why it is wrong or risky
The intended claim is about the ordered field `ℝ`. Restricting the witness to
`ℕ` makes the statement classically false: not every natural is a perfect square.

### Counterexample / diagnostic
`2` is not `m * m` for any `m : ℕ`.

### Corrected Lean statement
`∀ n : ℕ, 0 ≤ √(n : ℝ) ∧ √(n : ℝ) ^ 2 = (n : ℝ)`

### Faithfulness justification
The repaired theorem produces a nonnegative real whose square recovers `n`,
which is the content of “`n` has a real square root”.

### Reviewer note
A compiling proof of a perfect-square statement would not rescue the original
intent. Compilation on a changed domain is a different theorem.
-/

theorem case01_two_not_perfect_square : ¬ ∃ m : ℕ, m * m = 2 := by
  rintro ⟨m, hm⟩
  match m with
  | 0 => simp at hm
  | 1 => simp at hm
  | m + 2 =>
    have hmin : 4 ≤ (m + 2) * (m + 2) := by
      nlinarith
    have : 4 ≤ 2 := hmin.trans_eq hm
    exact (by decide : ¬ 4 ≤ 2) this

theorem case01_every_nat_has_real_sqrt (n : ℕ) :
    0 ≤ √(n : ℝ) ∧ √(n : ℝ) ^ 2 = (n : ℝ) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  exact Real.sq_sqrt (Nat.cast_nonneg n)

/-!
## CASE-02 — Truncated natural subtraction

### Natural-language intent
Subtracting `m` from `n` and adding `m` back recovers `n`.

### Candidate formalization
```
theorem nat_sub_add : ∀ n m : ℕ, n - m + m = n
```

### Verdict
Reject. On `ℕ` this is false whenever `m > n`.

### Defect classification
Incorrect domain / truncated subtraction.

### Why it is wrong or risky
`ℕ` subtraction is saturating: `0 - 1 = 0`. The algebraic identity holds in
`ℤ`, or on `ℕ` only under `m ≤ n`.

### Counterexample / diagnostic
`0 - 1 + 1 = 1 ≠ 0`.

### Corrected Lean statement
`∀ n m : ℕ, m ≤ n → n - m + m = n`

### Faithfulness justification
The repaired theorem is the actual identity for truncated subtraction, matching
the intended cancellation once the missing order hypothesis is restored.

### Reviewer note
Replacing `ℕ` by `ℤ` is also faithful to the unrestricted algebraic wording.
Either repair is acceptable; silently compiling the unrestricted `ℕ` form is not.
-/

theorem case02_nat_sub_add_counterexample : ¬ ∀ n m : ℕ, n - m + m = n := by
  intro h
  have := h 0 1
  simp at this

theorem case02_nat_sub_add_of_le {n m : ℕ} (hmn : m ≤ n) : n - m + m = n :=
  Nat.sub_add_cancel hmn

theorem case02_int_sub_add (n m : ℤ) : n - m + m = n := by
  abel

/-!
## CASE-03 — Rational completeness / √2

### Natural-language intent
The square root of two is a rational number.

### Candidate formalization
```
theorem sqrt_two_is_rational : ∃ q : ℚ, (q : ℝ) = √2
```

### Verdict
Reject. The statement is a standard irrationality theorem.

### Defect classification
Incorrect domain (`ℚ` versus `ℝ`).

### Why it is wrong or risky
`√2` exists in `ℝ` and is the correct real square root of `2`. Existence in `ℚ`
is a stronger, false claim.

### Counterexample / diagnostic
`Irrational √2`, which is definitionally `¬ ∃ q : ℚ, ↑q = √2`.

### Corrected Lean statement
`Irrational √2`, together with the real identity `√2 ^ 2 = 2`.

### Faithfulness justification
The intended existence claim is true in `ℝ` and false in `ℚ`. The repaired
pair records both facts instead of collapsing them.

### Reviewer note
Treating `√2` as a real constant does not justify a `ℚ`-typed existence
statement. Compilation of `√2` as a real is not a rational witness.
-/

theorem case03_sqrt_two_irrational : Irrational √2 :=
  irrational_sqrt_two

theorem case03_sqrt_two_sq : √2 ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

/-!
## CASE-04 — Square-root identity without nonnegativity

### Natural-language intent
Squaring the real square root recovers the original number.

### Candidate formalization
```
theorem sqrt_sq_all : ∀ x : ℝ, √x ^ 2 = x
```

### Verdict
Reject. The identity requires `0 ≤ x`.

### Defect classification
Missing positivity / incorrect domain of `√`.

### Why it is wrong or risky
`Real.sqrt` is defined for every real, but it sends nonpositive inputs to `0`.
The candidate is therefore false for every negative `x`.

### Counterexample / diagnostic
`√(-1) ^ 2 = 0 ≠ -1`.

### Corrected Lean statement
`∀ x : ℝ, 0 ≤ x → √x ^ 2 = x`

### Faithfulness justification
This is the standard characterizing identity of the nonnegative square root.

### Reviewer note
The candidate can be “repaired” by changing the conclusion to `√x ^ 2 = max x 0`.
That is a true theorem about Lean’s total `sqrt`, but it is not the usual
mathematical identity unless the reviewer states that totalization explicitly.
-/

theorem case04_sqrt_sq_neg_counterexample : √(-1 : ℝ) ^ 2 ≠ (-1 : ℝ) := by
  have h0 : √(-1 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  simp [h0]

theorem case04_sq_sqrt {x : ℝ} (hx : 0 ≤ x) : √x ^ 2 = x :=
  Real.sq_sqrt hx

/-!
## CASE-05 — Natural versus rational division

### Natural-language intent
Half of three is three halves.

### Candidate formalization
```
example : (3 / 2 : ℕ) = 1
```
or, worse, using that fact as if it were the rational identity.

### Verdict
Reject as a formalization of the rational claim. The `ℕ` calculation is true
and compiles, but it is a different operation.

### Defect classification
Coercion / domain mistake (truncated division).

### Why it is wrong or risky
`/` on `ℕ` is integer division. The same surface syntax on `ℚ` or `ℝ` is field
division. Silent coercion choices change the theorem.

### Counterexample / diagnostic
`(3 / 2 : ℕ) = 1` while `(3 : ℚ) / 2 = 3 / 2`.

### Corrected Lean statement
`(3 : ℚ) / 2 = 3 / 2` and `(3 : ℝ) / 2 ≠ 1`.

### Faithfulness justification
The repaired statements use field division on `ℚ` and `ℝ`, matching the
ordinary meaning of “half of three”.

### Reviewer note
When reviewing a candidate formalization, inspect the inferred type of `/`
before trusting a numeric `norm_num` success.
-/

theorem case05_nat_div_truncates : (3 / 2 : ℕ) = 1 := by
  norm_num

theorem case05_rat_half_of_three : (3 : ℚ) / 2 = 3 / 2 := by
  norm_num

theorem case05_real_half_of_three_ne_one : (3 : ℝ) / 2 ≠ 1 := by
  norm_num

/-!
## CASE-06 — Finite versus infinite: maxima in `ℕ`

### Natural-language intent
Every nonempty set of natural numbers has a greatest element.

### Candidate formalization
```
theorem every_nonempty_nat_set_has_max :
    ∀ s : Set ℕ, s.Nonempty → ∃ m ∈ s, ∀ n ∈ s, n ≤ m
```

### Verdict
Reject. `ℕ` is well-ordered, not finite.

### Defect classification
Finite versus infinite domain.

### Why it is wrong or risky
Least elements exist; greatest elements need an upper bound or finiteness.
The candidate silently treats `ℕ` as if it were a finite order.

### Counterexample / diagnostic
`Set.univ : Set ℕ` is nonempty and unbounded above.

### Corrected Lean statement
A nonempty *finite* set of naturals has a maximum.

### Faithfulness justification
The repaired theorem restores the missing finiteness hypothesis that makes the
maximum principle valid.

### Reviewer note
The well-ordering property is the dual statement with `≤` reversed. Swapping
min/max is a common candidate-statement error.
-/

theorem case06_univ_has_no_max :
    ¬ ∃ m : ℕ, ∀ n : ℕ, n ≤ m := by
  rintro ⟨m, hm⟩
  have := hm (m + 1)
  exact (Nat.not_succ_le_self m) this

theorem case06_not_every_nonempty_nat_set_has_max :
    ¬ ∀ s : Set ℕ, s.Nonempty → ∃ m ∈ s, ∀ n ∈ s, n ≤ m := by
  intro h
  obtain ⟨m, _, hmax⟩ := h Set.univ ⟨0, trivial⟩
  exact case06_univ_has_no_max ⟨m, fun n => hmax n trivial⟩

theorem case06_finite_nonempty_nat_set_has_max
    {s : Set ℕ} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ m ∈ s, ∀ n ∈ s, n ≤ m := by
  obtain ⟨m, hm, hmax⟩ := hs.toFinset.exists_max_image id (by simpa using hne)
  refine ⟨m, ?_, ?_⟩
  · simpa using hm
  · intro n hn
    simpa using hmax n (by simpa using hn)

/-!
## CASE-07 — Predecessor on `ℕ` versus `ℤ`

### Natural-language intent
Every integer has an immediate predecessor.

### Candidate formalization
```
theorem every_nat_has_pred : ∀ n : ℕ, ∃ m : ℕ, m + 1 = n
```

### Verdict
Reject if the intent is about all integers, and reject on `ℕ` as stated.

### Defect classification
Incorrect domain (`ℕ` versus `ℤ`).

### Why it is wrong or risky
`0 : ℕ` has no predecessor in `ℕ`. The statement is true on `ℤ`.

### Counterexample / diagnostic
No `m : ℕ` satisfies `m + 1 = 0`.

### Corrected Lean statement
`∀ n : ℤ, ∃ m : ℤ, m + 1 = n`

### Faithfulness justification
The integer successor is bijective. The repaired theorem is exactly that
surjectivity.

### Reviewer note
This is the same pattern as truncated subtraction: `ℕ` is not an additive group.
-/

theorem case07_zero_has_no_nat_pred : ¬ ∃ m : ℕ, m + 1 = 0 := by
  rintro ⟨m, hm⟩
  exact Nat.succ_ne_zero m hm

theorem case07_every_int_has_pred (n : ℤ) : ∃ m : ℤ, m + 1 = n :=
  ⟨n - 1, by abel⟩
