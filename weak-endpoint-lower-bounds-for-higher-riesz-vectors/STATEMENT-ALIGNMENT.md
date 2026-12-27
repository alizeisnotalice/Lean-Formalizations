# Weak Endpoint Lower Bounds for Higher Riesz Vectors

[Hexagon 2612.07585v1](https://hexagonmath.org/2612.07585v1) · [PDF](https://hexagonmath.org/pdf/2612.07585v1) · Namespace `PalomarR356`

- Public PDF SHA-256 `429fc706ec6a0bb0c3a5cbd2991d814d05ebea9153713473c686b0a70bf2f5ce`
- Source TeX SHA-256 `d5da5ecc8e958a75d20267a39c26e8b982f26b9ac2931aeee2ea8a7d1839bc61`

For integer k ≥ 1 and d ≥ max(2,k), ν is probability surface measure. The harmonics are real homogeneous harmonic polynomials restricted to the sphere. A normalized basis spans, is orthogonal, and has squared norms 1/n. Inputs are complex.

| Paper | Lean target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `vector_endpoint` | Every normalized basis gives an L² isometry for the principal-value vector. The weak constants for separate radii, one common radius and principal values decrease in that order and dominate D. For fixed k, D divided by 2^(1−k/2) d^(k/2−1)/Γ(k/2) tends to one. |
| Lemma 2.1, p. 2 | `point_mass` | For every finite harmonic list, the weak L¹ quasi-norm of the vector kernel length equals D times the ν-average of its angular length and bounds all three endpoint constants from below. |
| Proposition 4.1, p. 4 | `scalar_order` | For spherical supremum norm one, the supremal spherical L¹ norm lies between cₖ/√d and Cₖ/√d with positive constants independent of d. |
| Proposition 5.1, p. 4 | `strong_growth` | For every choice of normalized bases across dimensions and each mode, the supremum of the strong Lᵖ norms is at least cₖ(p−1)^(−k/2) for 1 < p ≤ 1 + 1/max(2,k). |

D = 2Γ((d+k)/2)/(d Γ(d/2) Γ(k/2)). Endpoint tests use smooth compactly supported inputs of L¹ norm one and strict superlevel sets. Strong tests use the full Lᵖ unit sphere. Principal values use the right limit of physical truncations at zero. The targets give norm statements without a separate convergence theorem.

## Additional actual Section 3 claims

The original Section 3 is independently represented by the auxiliary audit
`scripts/auxiliary.json`: `R356.Actual.distinct_vector_bounds`,
`actual_distinct_l2_contraction`, `actual_distinct_angular_lower`,
`actual_distinct_weak_lower`, `distinct_factor_tendsto`,
`ordered_fiber_card`, `actual_ordered_l2_repeat`,
`actual_ordered_pv_repeat`, `actual_ordered_M_repeat`,
`actual_ordered_sep_repeat`, and `actual_ordered_weak_scaling`
(in namespace `R356.Actual`). These are the actual distinct-coordinate angular,
operator contraction, lower bound and ordered/unordered multiplicity identities,
not a surrogate finite list. The verifier checks their named axioms directly
in addition to the four independent numbered comparison targets.
