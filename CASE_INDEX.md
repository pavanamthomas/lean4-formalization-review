# Case index

This index is the catalogue of executable review cases. Candidate
formalizations live only in comments. The identifiers below are the Lean
declarations that compile.

| ID | Module | Intent in brief | Defect class | Executable identifiers |
| --- | --- | --- | --- | --- |
| CASE-01 | `DomainErrors` | Every natural has a real square root | Domain / `ℕ` versus `ℝ` | `case01_two_not_perfect_square`, `case01_every_nat_has_real_sqrt` |
| CASE-02 | `DomainErrors` | Subtraction cancels after adding back | Domain / truncated `ℕ` subtraction | `case02_nat_sub_add_counterexample`, `case02_nat_sub_add_of_le`, `case02_int_sub_add` |
| CASE-03 | `DomainErrors` | `√2` is rational | Domain / `ℚ` versus `ℝ` | `case03_sqrt_two_irrational`, `case03_sqrt_two_sq` |
| CASE-04 | `DomainErrors` | Squaring `√x` recovers `x` | Missing positivity | `case04_sqrt_sq_neg_counterexample`, `case04_sq_sqrt` |
| CASE-05 | `DomainErrors` | Half of three is three halves | Coercion / `ℕ` division | `case05_nat_div_truncates`, `case05_rat_half_of_three`, `case05_real_half_of_three_ne_one` |
| CASE-06 | `DomainErrors` | Every nonempty subset of `ℕ` has a maximum | Finite versus infinite | `case06_univ_has_no_max`, `case06_not_every_nonempty_nat_set_has_max`, `case06_finite_nonempty_nat_set_has_max` |
| CASE-07 | `DomainErrors` | Every integer has a predecessor | Domain / `ℕ` versus `ℤ` | `case07_zero_has_no_nat_pred`, `case07_every_int_has_pred` |
| CASE-08 | `QuantifierErrors` | Every real is bounded above by an integer | Quantifier order | `case08_no_uniform_int_bound`, `case08_archimedean_pointwise` |
| CASE-09 | `QuantifierErrors` | Metric limit prefix | Quantifier order / limits | `MetricLimit`, `LocallyConstantLimit`, `case09_id_tends_to_zero`, `case09_id_not_locally_constant_at_zero`, `case09_constant_is_locally_constant` |
| CASE-10 | `QuantifierErrors` | `4` has a real square root | Uniqueness / existential | `case10_two_real_sqrts_of_four`, `case10_not_unique_real_sqrt_four`, `case10_exists_real_sqrt_four`, `case10_unique_nonneg_sqrt_four` |
| CASE-11 | `QuantifierErrors` | Contentful claim about negative naturals | Vacuous truth | `case11_vacuous_neg_nat`, `case11_no_neg_nat`, `case11_not_vacuous_on_int` |
| CASE-12 | `QuantifierErrors` | The sequence `n ↦ n` is bounded | Quantifier scope | `case12_pointwise_bound`, `case12_nats_unbounded` |
| CASE-13 | `MissingAssumptions` | `a / b * b = a` | Missing nonzero | `case13_div_zero_counterexample`, `case13_div_mul_cancel` |
| CASE-14 | `MissingAssumptions` | Multiplication preserves `≤` | Missing positivity / inequalities | `case14_mul_le_neg_counterexample`, `case14_mul_le_of_nonneg` |
| CASE-15 | `MissingAssumptions` | Right cancellation of multiplication | Missing nonzero / equality | `case15_cancel_zero_counterexample`, `case15_mul_right_cancel` |
| CASE-16 | `MissingAssumptions` | Every real is invertible | Missing invertibility | `case16_zero_inv_counterexample`, `case16_mul_inv_cancel` |
| CASE-17 | `MissingAssumptions` | Group multiplication commutes | Hidden typeclass | `case17_matrix_not_comm`, `case17_comm_group_mul_comm` |
| CASE-18 | `MissingAssumptions` | Injective endofunctions are surjective | Hidden `Finite` | `case18_succ_injective`, `case18_succ_not_surjective`, `case18_not_inj_imp_surj`, `case18_finite_inj_iff_surj` |
| CASE-19 | `MissingAssumptions` | Squares are nonnegative | Unnecessary assumption | `case19_neg_square`, `case19_sq_nonneg` |
| CASE-20 | `MissingAssumptions` | Limits in `ℝ` are unique | Missing `NeBot` / limits | `case20_bot_tends_everywhere`, `case20_limit_not_unique_along_bot`, `case20_tendsto_nhds_unique` |
| CASE-21 | `LogicalStructure` | Continuous functions are bounded | Implication / missing compactness | `case21_id_continuous`, `case21_id_unbounded`, `case21_not_continuous_implies_bounded`, `case21_continuousOn_Icc_bounded` |
| CASE-22 | `LogicalStructure` | `x^2 = y^2` iff `x = ± y` | Iff versus implication | `case22_neg_sq_eq`, `case22_not_sq_eq_imp_eq`, `case22_sq_eq_iff` |
| CASE-23 | `LogicalStructure` | `√(x^2) = \|x\|` | Over-strong formalization | `case23_sqrt_sq_neg`, `case23_sqrt_sq_eq_abs` |
| CASE-24 | `LogicalStructure` | Infinitely many primes | Under-strong formalization | `case24_exists_prime`, `case24_infinite_primes` |
| CASE-25 | `LogicalStructure` | Not every natural is even | Logical equivalence | `case25_not_all_even`, `case25_not_all_odd`, `case25_not_forall_iff_exists_not` |
| CASE-26 | `LogicalStructure` | `f` is monotone | Missing hypothesis / too strong | `case26_candidate_implies_const`, `case26_id_not_candidate`, `case26_id_monotone` |
| CASE-27 | `Counterexamples` | `x ↦ x^2` is injective | Injectivity / counterexample repair | `case27_sq_not_injective`, `case27_sq_injOn_nonneg` |
| CASE-28 | `Counterexamples` | Every real is a square | Surjectivity | `case28_neg_one_not_square`, `case28_sq_not_surjective`, `case28_every_nonneg_is_square` |
| CASE-29 | `Counterexamples` | Membership in a union | Sets and membership | `case29_union_not_left`, `case29_mem_union_iff` |
| CASE-30 | `Counterexamples` | `(a+b)^2 = a^2 + b^2` | Algebra | `case30_add_sq_counterexample`, `case30_add_sq` |
| CASE-31 | `Counterexamples` | Every real function is continuous | Continuity | `stepFn`, `case31_step_not_continuousAt_zero`, `case31_not_all_continuous`, `case31_id_continuous` |
| CASE-32 | `Counterexamples` | `\|x\| < a` iff `x < a` | Inequalities | `case32_abs_lt_not_right`, `case32_abs_lt` |
| CASE-33 | `StatementFaithfulness` | Sum of evens is even | Faithfulness / wrong operation | `case33_even_mul`, `case33_even_add` |
| CASE-34 | `StatementFaithfulness` | `9` has a nonnegative square root | Over-strong uniqueness | `case34_exists_nonneg_sqrt_nine`, `case34_unique_nonneg_sqrt_nine` |
| CASE-35 | `StatementFaithfulness` | `2` is the unique even prime | Under-strong existence | `case35_exists_even_prime`, `case35_even_prime_eq_two` |
| CASE-36 | `StatementFaithfulness` | `a/a = 1` for all reals | Hidden totalization | `case36_zero_div_zero`, `case36_not_div_self_all`, `case36_div_self` |
| CASE-37 | `ReviewerCases` | `f ∘ g` injective implies `f` injective | Functions / implication direction | `case37_inj_comp_not_left`, `case37_inj_comp_right` |
| CASE-38 | `ReviewerCases` | Continuous at a point implies continuous | Continuity | `spike`, `case38_spike_continuousAt_one`, `case38_spike_not_continuousAt_zero`, `case38_not_continuousAt_imp_continuous`, `case38_continuous_iff_continuousAt` |
| CASE-39 | `ReviewerCases` | Every element of `∅` is even | Vacuous truth / sets | `case39_empty_all_even`, `case39_empty_all_odd`, `case39_empty_has_no_mem` |
| CASE-40 | `ReviewerCases` | `<` iff `≤` | Inequalities / iff | `case40_not_lt_iff_le`, `case40_lt_iff_le_and_ne` |

## Counts by defect family

These buckets overlap because one case can illustrate more than one defect.
The numbers below count primary placements.

| Family | Primary cases | Count |
| --- | --- | --- |
| Domain / type / coercion | CASE-01, 02, 03, 05, 07 | 5 |
| Quantifier order / scope | CASE-08, 09, 12 | 3 |
| Missing assumptions | CASE-04, 13, 14, 15, 16, 20 | 6 |
| Hidden typeclass / finiteness | CASE-06, 17, 18 | 3 |
| Logical structure / strength | CASE-21, 22, 23, 24, 25, 26, 33, 34, 35 | 9 |
| Counterexample-guided repair | CASE-27, 28, 29, 30, 31, 32 | 6 |
| Vacuity | CASE-11, 39 | 2 |
| Continuity / limits / functions | CASE-31, 37, 38 | 3 |
| Inequality characterization | CASE-40, 32 | 2 |
| Lean totalization | CASE-36 | 1 |

Executable case count: **40**.
