# Q21 statement alignment

## Source

[A square-root lower bound for centered cubes from finite product grids](https://hexagonmath.org/2612.03476v1), Hexagon 2612.03476v1, version 1, four pages.

Yibo Peng¹, Haotian Tang¹, and Zhihao Zheng²

1. School of Mathematical Sciences, Beijing Normal University, Beijing, China
2. School of Physics and Astronomy, Beijing Normal University, Beijing, China

PDF SHA-256 `a0e2ad7e5b7c01a0eeea7dfe896cddcd5120ac1c931d706a80901af9d421008a`

All five declarations are in the namespace `PalomarQ21`. The printed page numbers below identify the statements.

| Paper | Page | Lean declaration | Content |
| --- | --- | --- | --- |
| Theorem 1.1 | 1 | `centered_cube_lower_bound` | The liminf of the optimal weak constant divided by √n is at least L(2 − 1/ℓ), which exceeds 0.28838. |
| Theorem 1.2 | 1 | `finite_grid_lower_bound` | For each fixed integer m ≥ 4 the grid liminf is at least L(Pₘ), with L(P₄) > 0.09515. |
| Lemma 3.1 | 2 | `transition_probability` | The one-coordinate transition probability, the uniform quadratic error and both bounds in (3.1), ρ < 1, the conditional binomial law and its mean. |
| Lemma 3.2 | 3 | `short_range_ballot` | For one C > 0 and all sufficiently large n, uniformly over j and D, the simultaneous short-range ballot event has probability at least 1 − γ, with γ < 1. |
| Lemma 3.3 | 3 | `long_range_tail` | Uniform convergence to zero of the probability of at least one failure at H < h ≤ J − j. |

## Representation choices

**Page 1.** The space is `Fin n → ℝ` with product Lebesgue measure. The cube includes both faces in each coordinate. The maximal average is a supremum over all positive real sides. The test functions are integrable real-valued representatives. Absolute values give precisely the same family of nonnegative densities as absolute values of complex integrable functions. The optimal constant is the infimum of all admissible nonnegative extended real constants. The threshold is strict for the weak inequality. For the finite grid, existence of an index with average at least the level expresses the non-strict finite maximum condition. One vector of spacings in the closed box is used for the entire range from zero through ⌊nPₘ⌋.

Both liminfs use the order on the extended nonnegative reals, so the definitions also cover unbounded suprema. No conversion of a possibly infinite optimal constant to a real number occurs. The index n ranges over natural numbers tending to infinity, which makes the value at zero irrelevant. The lower endpoints are real integrals embedded by `ENNReal.ofReal`. On the stated domain the integrands are nonnegative. The interval integral defining L uses the Lean value at the single singular endpoint p = 0, which does not affect the Lebesgue integral. The two strict decimal comparisons use exact rational numbers.

**Pages 2–3.** The sample space records an independent triple in each coordinate. The first entry has an atom of mass 1/(2aℓ) at zero and density 1/(2a) on (0,P). The second is uniform on the m indices starting at zero. The last is uniform on [−1/2,1/2]. The map `center` scales the noise by the sampling side and adds it to the selected site. Thus the base product measure is independent of j, while the sampled center and all events involving it depend on j. Subsequent tests keep the center fixed. The conditional measure is the restriction to the exact double set D divided by its mass. Lemma 3.1 makes positivity and finiteness of this conditioning mass explicit.

The compact interval I is written as [l,r] with 0 < l ≤ r < P, including singleton intervals. An empty interval gives no cases. The restrictions n > 0 and j ≤ J specify the original sampling range. In Lemma 3.1, the same constant bounds the absolute remainder by C times u² on the entire closed range from zero through P − j/n. The binomial conclusion gives every point mass, including zero mass above n − j, and the integral for the mean. It also includes the immediate case h = 0. In Lemmas 3.2 and 3.3, the eventual bound in n precedes the quantifiers over j and D. The last statement uses every positive real tolerance to express uniform little-o for a nonnegative probability.
