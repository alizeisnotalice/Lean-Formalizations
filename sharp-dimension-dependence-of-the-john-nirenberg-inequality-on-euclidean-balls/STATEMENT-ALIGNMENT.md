# Sharp dimension dependence of the John–Nirenberg inequality on Euclidean balls

[Hexagon 2612.06035v2](https://hexagonmath.org/2612.06035v2) · [PDF](https://hexagonmath.org/pdf/2612.06035v2) · `Q18`

On p. 1, balls have arbitrary centers and finite positive radii. Open balls give the same means as closed balls. The local Lᵖ condition tests every subball, including the parent, and leaves values outside the parent arbitrary. The global condition tests every ball in ℝᵈ and requires local Lᵖ membership. Both denominators are extended nonnegative infima over positive real D for which the strict tail about the ball mean is at most 2 exp(−t/D) for every t > 0 under normalized volume. The empty infimum is infinity.

| Source | Target | Scope |
|---|---|---|
| Theorem 1.1, p. 2 | `sharp_dimension_dependence` | One pair of positive constants and one sufficiently large dimension threshold work for all real 1 ≤ p ≤ 2. The local denominator has order √d and the global one has order log d/log log d, both with oscillation at most one. Taking the threshold ≥ 3 keeps log log d positive. |
| Proposition 2.1, p. 3 | `interior_exponential_estimate` | For local N₁ ≤ 1 on B₀ and B(z,64s) ⊆ B₀, the conditioned tail about m(z,s) is ≤ C exp(−cu) for every u > 0 and the first absolute deviation is ≤ C. |
| Lemma 2.2, p. 3 | `full_gaussian_oscillation` | For local N₁ ≤ 1 on U, center f by its U-mean and extend by zero. The mean absolute deviation under the full Gaussian is ≤ A for ‖z‖ ≤ 1/2 and 0 < s ≤ 1/64, with absolute A ≥ 1. |
| Lemma 3.1, p. 6 | `compare_interior_means` | Under the same local bound, 0 < η ≤ 1/2 and 1−‖z‖ ≥ η/2 imply that m(z,η/256) and m(0,1/128) differ by at most C₀√d log(2/η). |
| Lemma 3.2, p. 7 | `restore_prefactor` | On any probability space, integrable real X with mean μ and mean absolute deviation ≤ 1. A strict tail ≤ K exp(−t/S) about any a, for K,S ≥ 1 and all t > 0, gives the prefactor two about μ with T = 8S log(4K) and D = max{8S,T/log(2T)}. |
| Proposition 4.1, p. 9 | `local_level_set` | For every sufficiently large d, a bounded nonnegative F on U has local N₂ and absolute U-mean ≤ C. The exact level √d log d/2 has probability ≥ c/d⁶⁴. |
| Proposition 5.1, p. 10 | `global_level_set` | For every sufficiently large d, a bounded nonnegative F on ℝᵈ has global N₂ and absolute U-mean ≤ C. The exact level (log d)/2−2 log log d has probability ≥ c/(log d)² in U. |
| Remark 5.2, p. 11 | `variable_prefactor` | For global N₁ ≤ 1, prefactor C√d works on every ball for every t > 0, at rate c for bounded Borel functions and c/2 in general. Lean states this for every d ≥ 1. For sufficiently large d, a normalized Proposition 5.1 example with N₂ ≤ 1 exceeds its U-mean by more than c₀ log d with probability ≥ c/(log d)². At any rate λ > 0 a universal N₂ prefactor must therefore be ≥ c d^(c₀λ)/(log d)². |

U is the unit ball. The three Gaussian estimates use the explicit convention on p. 3 of sufficiently large d and bounded Borel f, with constants independent of the bound on f. The full law is that of z+sG/√d for standard Gaussian G and s > 0. Conditioning on B(z,2s) defines the law used for m. Theorem 1.1 has no boundedness hypothesis. The upper statement in Remark 5.2 is formulated for every integer d ≥ 1. This is proved directly in the PositiveDimension section of Solution.lean: the lateral-kernel and separation bounds are re-established for d ≥ 1, the rough prefactor is retained as 80d, and the fourth-root estimate yields 4√d at rate 1/16384. Actual truncation halves the rate for general data. This avoids assuming a dimension-free small-dimensional bound or simply reusing the original d ≥ 80 receiver. The lower direction remains eventual, as in the source.

PDF SHA-256 `c351a9fc85a2bf4d7c4867c26b3d2594d386a63773459770bd08aa4a273ebd46`
