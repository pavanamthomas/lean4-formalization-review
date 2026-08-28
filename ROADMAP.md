# Roadmap

CASE-09 defines `MetricLimit` and a swapped-quantifier cousin. Proving equivalence to mathlib `Tendsto f (𝓝 a) (𝓝 L)` for the ε-δ formulation is the main open item. Until that lands, the index should keep saying the definitions are not interchangeable.

Cases beyond CASE-40 would need a new defect class or a genuinely new failure mode. Duplicating an existing pattern under a new number is not useful.

Reviewer repairs in `ReviewerCases.lean` (CASE-37–40) compose earlier defect types. A follow-up should be compositional — e.g. a continuity-at-a-point claim with a missing punctured neighbourhood — not another standalone division-by-zero row.
