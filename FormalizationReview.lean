/-
Copyright (c) 2026 Contributors to lean4-formalization-review. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import FormalizationReview.StatementFaithfulness
import FormalizationReview.DomainErrors
import FormalizationReview.QuantifierErrors
import FormalizationReview.MissingAssumptions
import FormalizationReview.Counterexamples
import FormalizationReview.LogicalStructure
import FormalizationReview.ReviewerCases

/-!
# Formalization review

This library is a public, executable catalogue of formalization-review cases.
Each case separates five judgments that a compile-or-fail check often
collapses:

1. **Compilation correctness** — the text is a well-typed Lean declaration.
2. **Statement faithfulness** — the declaration means the intended mathematics.
3. **Proof correctness** — a proof of that declaration is valid.
4. **Hidden or missing assumptions** — side conditions, typeclasses, and domains.
5. **Strength and vacuity** — the statement is not accidentally stronger,
   weaker, or empty of content.

Incorrect candidate formalizations appear only in comments. Every executable
theorem in this repository is intended to compile without placeholders.
-/
