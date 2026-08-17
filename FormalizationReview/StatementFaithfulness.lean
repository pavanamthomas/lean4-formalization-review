/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Statement faithfulness versus compilation

A declaration can compile, even with a correct proof, and still fail to
express the intended mathematics. These cases separate those judgments.
-/

/-!
## CASE-33 — True theorem, wrong operation

### Natural-language intent
The sum of two even natural numbers is even.

### Candidate formalization
```
theorem even_mul_of_even (n m : Nat) (hn : Even n) (hm : Even m) : Even (n * m)
```

### Verdict
The candidate compiles and is true, but it formalizes a different theorem.

### Defect classification
Statement faithfulness / compilation versus meaning.

### Why it is wrong or risky
A successful build of the product statement does not confirm the sum
statement. Review that stops at "it compiles" will accept the wrong claim.

### Counterexample / diagnostic
The candidate is not a counterexample to the intent; it is a sibling theorem.
The diagnostic is the mismatch of `*` versus `+`.

### Corrected Lean statement
`Even n -> Even m -> Even (n + m)`

### Faithfulness justification
The repaired theorem uses addition, matching the verbal claim.

### Reviewer note
Compare the main symbol in the conclusion with the source-language operation
before accepting a candidate proof.
-/

theorem case33_even_mul {n m : Nat} (hn : Even n) (_hm : Even m) : Even (n * m) :=
  Nat.even_mul.mpr (Or.inl hn)

theorem case33_even_add {n m : Nat} (hn : Even n) (hm : Even m) : Even (n + m) :=
  Nat.even_add.mpr (iff_of_true hn hm)

/-!
## CASE-34 — Stronger than intended uniqueness

### Natural-language intent
`9` has a nonnegative real square root.

### Candidate formalization
```
theorem unique_nonneg_sqrt_nine : ExistsUnique (fun x : Real => 0 <= x /\ x ^ 2 = 9)
```

### Verdict
The candidate is true, but uniqueness was not requested.

### Defect classification
Over-strong formalization / uniqueness.

### Why it is wrong or risky
Over-strength is not automatically a bug: the unique statement implies the
intended existence statement. It becomes a defect when later proofs rely on
uniqueness that the source text did not provide, or when the unique form is
copied to a setting where uniqueness fails.

### Counterexample / diagnostic
The same unique pattern is false for `x ^ 2 = 9` without `0 <= x`.

### Corrected Lean statement
`Exists x : Real, 0 <= x /\ x ^ 2 = 9`

### Faithfulness justification
Existence matches the intent. Uniqueness is recorded separately as an extra
theorem, not as a silent upgrade.

### Reviewer note
Prefer the weaker faithful statement as the official formalization of the
source sentence, and keep uniqueness as a companion lemma.
-/

theorem case34_exists_nonneg_sqrt_nine : Exists (fun x : Real => 0 <= x /\ x ^ 2 = 9) :=
  ⟨3, by norm_num⟩

theorem case34_unique_nonneg_sqrt_nine : ExistsUnique (fun x : Real => 0 <= x /\ x ^ 2 = 9) := by
  refine ⟨3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro y ⟨hy0, hy⟩
  have : y ^ 2 = (3 : Real) ^ 2 := by
    rw [hy]
    norm_num
  exact (sq_eq_sq₀ hy0 (by norm_num : (0 : Real) ≤ 3)).mp this

/-!
## CASE-35 — Weaker than intended: one even prime

### Natural-language intent
`2` is the unique even prime.

### Candidate formalization
```
theorem exists_even_prime : Exists (fun p : Nat => Nat.Prime p /\ Even p)
```

### Verdict
The candidate is true and far weaker than uniqueness.

### Defect classification
Under-strong formalization.

### Why it is wrong or risky
Existence of an even prime is `Nat.prime_two` plus `Even 2`. The intended
claim rules out every other even number.

### Counterexample / diagnostic
`4` is even and not prime, so uniqueness has content beyond existence.

### Corrected Lean statement
`Nat.Prime p -> Even p -> p = 2`

### Faithfulness justification
The repaired implication is the uniqueness half of "the only even prime is 2".

### Reviewer note
Pair existence and uniqueness explicitly when the source uses "the only".
-/

theorem case35_exists_even_prime : Exists (fun p : Nat => Nat.Prime p /\ Even p) :=
  ⟨2, ⟨Nat.prime_two, even_two⟩⟩

theorem case35_even_prime_eq_two {p : Nat} (hp : Nat.Prime p) (he : Even p) : p = 2 := by
  rcases hp.eq_two_or_odd' with h | hodd
  · exact h
  · exact (Nat.not_even_iff_odd.mpr hodd he).elim

/-!
## CASE-36 — Lean totalization of division by zero

### Natural-language intent
`a / a = 1` for every real number `a`.

### Candidate formalization
```
theorem div_self_all : forall a : Real, a / a = 1
```

### Verdict
Reject. The identity fails at zero because Lean defines `a / 0 = 0`.

### Defect classification
Hidden totalization / missing assumption / coercions of `/`.

### Why it is wrong or risky
The statement is type-correct and looks like a field axiom. Its failure is
easy to miss if the reviewer only tests nonzero values.

### Counterexample / diagnostic
`0 / 0 = 0`, not `1`.

### Corrected Lean statement
`forall a : Real, a != 0 -> a / a = 1`

### Faithfulness justification
This is `div_self`.

### Reviewer note
Compilation of `/` never requires a nonzero proof. Faithfulness does.
-/

theorem case36_zero_div_zero : (0 : Real) / 0 = 0 :=
  div_zero 0

theorem case36_not_div_self_all : ¬ (forall a : Real, a / a = 1) := by
  intro h
  have := h 0
  simp at this

theorem case36_div_self {a : Real} (ha : a ≠ 0) : a / a = 1 :=
  div_self ha
