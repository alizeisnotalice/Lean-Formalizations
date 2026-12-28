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
