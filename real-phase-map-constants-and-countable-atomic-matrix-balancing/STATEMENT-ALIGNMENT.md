# Statement alignment

Source: [Hexagon 2612.08445v1](https://hexagonmath.org/2612.08445v1).
The manuscript source SHA-256 is `b340e2f19449c7e61a1508f58c4061fa70dcd96687b0500ec6e92c2dc342ef3d`.
The four numbered environments are mapped below.

| Manuscript | Independent target(s) in namespace `PalomarR450` | Actual proof(s) in namespace `R450` |
|---|---|---|
| Theorem 1.1 (thm:sharp), fixed dimensions and arbitrary dimensions | `sharp_fixed`, `sharp_uniform` | `finite_sharp_supremum`, `uniform_sharp_supremum` |
| Explicit gamma formulas, rank one, asymptotics | `sharp_formula_real`, `sharp_formula_complex`, `sharp_rank_one_real`, `sharp_rank_one_complex`, `sharp_asymptotic_real`, `sharp_asymptotic_complex` | `uniformConst_real`, `uniformConst_complex`, `uniformConst_rankOne_real`, `uniformConst_rankOne_complex`, `real_asymptotic_constant`, `complex_asymptotic_constant` |
| Theorem 2.1 (thm:duality), actual matrix weights and density maximum | `finite_duality`, `finite_minimal`, `finite_amplification_attains` | `actual_finite_balancing_literal`, `actual_matrix_minimal`, `finite_cb_attained_level` |
| Lemma 3.1 (lem:gaussian), arbitrary rank-bounded B and density state | `gaussian_rank_lower`, `gaussian_density_upper` | same names |
| Gaussian conventions and scalar moment identity | `gaussian_normalization`, `gaussian_scalar_moment` | `scalarGaussian_second`, `gaussian_scalar_moment`; `gaussian_product_law` identifies the independent product with the rotation-invariant Gaussian |
| Theorem 4.1 (thm:countable), arbitrary Hilbert spaces | `countable_minimal`, `countable_balancing` | `actual_countable_minimal_existence`, `actual_countable_balancing`, `minimal_factor_rank_bound`, `atomicAmpOperator_entries` |

Finite-dimensional real/complex Hilbert operators are represented in
orthonormal coordinates by rectangular Mathlib matrices with the scoped
Euclidean spectral norm. Supremum ratios range over every finite family
with positive phase norm, equivalent to a nonzero atom by
`phaseNorm_zero_iff` and finiteness of the norm. Every positive matrix
level and every family of contractions is present in `cbNorm`. The fixed
dimension rank parameter is positive and bounded by both dimensions;
the uniform result allows every positive pair of dimensions.

The balancing infimum ranges over actual positive-definite matrices with
their actual inverses; the density maximum includes all positive
semidefinite trace-one states, including singular ones. Equality of
the infimum, amplification supremum, and achieved density value is
proved, including the all-zero case. Minimal internal factors exist
with their literal matrix ranks. The finite-level attainment statement
includes the bound max(d,e) noted at the end of the manuscript's proof.

Each Gaussian coordinate is the normalized real Gaussian on the
underlying real inner-product space of the real or complex field. Its
variance normalization is checked by the exact second moment; the
measure is the finite independent product, not an assumed law. Rank
padding does not require r ≤ d in the Gaussian lemma.

The arbitrary Hilbert-space theorem assumes only the original finite
phase supremum bound and finite rank bound. It is quantified over any
minimal injective factorization, with zero atoms modeled by zero
internal dimension. Actual sums over finite subsets converge along
the finite-subset filter at every vector for every bounded scalar
sequence. At every matrix level actual amplified vector sums converge,
and their unit-ball supremum is the complete norm, equal to the
supremum over finite subsets. The scalar matrix entries agree with
the infinite scalar atomic sums by `atomicAmpOperator_entries`.
No nonatomic map or separability assumption is introduced.
