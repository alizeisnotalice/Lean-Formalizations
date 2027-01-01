# Exact public source crosswalk

The fixed source is [Hexagon 2612.08465v1](https://hexagonmath.org/2612.08465v1), original TeX SHA-256: ea4b1bb7d4a7b87dcf9bb77c00bce12ef96659464ec0f5de365df4322354532e.

| Original numbered result | Independent comparison theorem | Actual Lean proof |
|---|---|---|
| Theorem 1.1 | `PalomarR529.theorem_1_1` | `R529.actual_manuscript_factor` |
| Corollary 1.2 | `PalomarR529.corollary_1_2` | `R529.actual_weighted_kakeya`, intrinsic fiber measure identity |
| Lemma 2.1 | `PalomarR529.lemma_2_1` | `R529.actual_radial_isotropy_stops`, exact CFC square-root recurrence and computed stopping budget |
| Lemma 3.1 | `PalomarR529.lemma_3_1` | `R529.actual_line_variation` |
| Lemma 4.1 | `PalomarR529.lemma_4_1` | `R529.actual_tensor_entropy` |
| Lemma 5.1 | `PalomarR529.lemma_5_1` | `R529.actual_local_determinant` |
| Final higher factorization theorem (Section 8) | `PalomarR529.theorem_8_higher` | `R529.actual_manuscript_higher` |

The line-factor theorem has ordinary real line integrals, finite values at every point, and one common full-measure set for all tuples. The weighted endpoint uses arbitrary sigma-finite direction measures and the genuine Lebesgue measures on the orthogonal subspaces. The deterministic matrix iteration is exactly the inverse positive square-root update; the source proof includes the quantitative finite bound with the explicit strictly positive descent gap. The line variation theorem holds for every direction, including the original unit vectors.

For the higher theorem the Grassmannian is represented by actual subspaces of the prescribed dimension with Borel data given by orthogonal projection. The integral over every translate is normalized Euclidean Hausdorff measure, agreeing with intrinsic Lebesgue measure. The actual BL constant is the infimum of valid constants for every measurable nonnegative input on the complementary subspaces, possibly infinity, so its inverse is zero in the unbounded case. The algebraic theorem uses the regular fiber where the defining polynomial gradients are independent and the tangent is their derivative kernel. Countable normalization yields everywhere-finite joint factors, the plane bound one, the degree bound (even with coefficient one), and one common full-measure set for every finite scaling-balanced BL datum.

## Section 7: necessity of determinant power one

The final paragraph of Section 7 (the paragraph beginning “A first power of the determinant is necessary”) is unnumbered but carries a substantive mathematical conclusion. The supplement formalizes it using the same Euclidean direction and intrinsic volume definitions, with dimension `n = m + 1`, `m ≥ 1`.

| Original claim | Independent comparison theorem | Actual Lean proof |
|---|---|---|
| Projected volume is δ and intersection is the full parallelotope of volume δ | `PalomarR529Necessity.projected_cylinders` | `R529.necessity_projected_volume`, `R529.necessity_cylinder_intersection`, `R529.necessityCylinder_volume` |
| Exact ratio with determinant power α is δ^((α−1)/(n−1)) | `PalomarR529Necessity.exact_atomic_ratio` | `R529.necessity_exact_ratio`, `R529.necessity_atomic_direction_integral`, `R529.necessity_direction_mass` |
| No finite constant survives for α < 1 | `PalomarR529Necessity.first_power_necessary` | `R529.actual_determinant_first_power_necessary` |

The independent statements use real unit directions, exact linear images of closed cubes under the genuine orthogonal projections, Lebesgue volume on the orthogonal submodules, and the product of true Dirac measures. Each independent tuple has strictly positive determinant δ. Near-parallel unit directions realize every δ in (0,1); the exact ratio diverges as δ tends to zero when α < 1. No grid, finite truncation, surrogate volume or conditional geometric identity is substituted. See `R529/NecessityGeometry.lean`, `NecessityChallenge.lean` and `NecessitySolution.lean`.
