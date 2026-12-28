# Statement alignment

The source is the manuscript [Fourier gaps and exact low-degree projections of monotone Boolean functions, v1](https://hexagonmath.org/2612.08577v1), with TeX SHA-256 `e8c92016ba337b4064fc2c721760cea15d9880a0c750fac15586bda0cd3388e6`. The exact five numbered result environments are represented below.

| Original result | TeX label | Independent Comparator target | Mathematical endpoint |
| --- | --- | --- | --- |
| Theorem 2.1 | `th:gap` | `PalomarR572.theorem_gap` | `R572.actual_theorem_gap` |
| Theorem 2.2 | `th:realize` | `PalomarR572.theorem_realize` | `R572.actual_theorem_realize` |
| Theorem 2.3 | `th:counts` | `PalomarR572.theorem_counts` | `R572.actual_theorem_counts` |
| Lemma 3.1 | `lem:squares` | `PalomarR572.lemma_squares` | `R572.actual_lemma_squares` |
| Lemma 6.1 | `lem:integer` | `PalomarR572.lemma_integer` | `R572.actual_lemma_integer` |

## Definitions and quantifiers

- `Cube n = Fin n → Bool` uses the coordinatewise order. Walsh characters use the manuscript's sign convention `2x-1`; the coefficients and norms use actual finite uniform means. The low-degree projection is the sum over all Walsh characters with cardinality at most the specified degree, not a surrogate matrix or restriction to symmetric polynomials. The monomial moments use **unnormalized** sums and a genuine integer witness for each moment.
- Theorem 2.1 includes greatest-element existence for every `n ≥ 2`, two-sided eventual bounds by positive fixed constants times `n^(1/3)`, the precise eventual epsilon formulation of the stated limsup upper bound, and actual balanced equal-positive-influence witnesses depending on every coordinate. The upper constants do not replace the exact sharp limsup constant.
- Theorem 2.2 quantifies all sufficiently large dimensions, all integers `d ≥ 2`, every real `b ∈ [1/3,2/3]`, every positive real `J` satisfying both original inequalities, and **every** real degree-at-most-`d` polynomial satisfying the original (L^2) radius and integer moments. It proves the actual count of *distinct* monotone Boolean functions with exact projection, and separately the necessity of integer moments for any Boolean realization.
- Theorem 2.3 includes the necessary influence range for every balanced equal-positive-influence monotone function in dimensions at least two, and for the eventual feasible integral affine interior includes positivity of the realization count plus both upper and lower bounds of its natural logarithm. The count includes the exact total influence and gap constraints. The upper count uses the original sampled neighbor inference and actual finite record coding; it does not impose symmetry.
- Lemma 3.1 retains the original bounded real response, ordered strictly positive coefficients, degree-`2m` projection identity, both finite inequalities and every integer `h` in range. The original one-based coefficient index `i ≥ m` appears as `m ≤ i.val+1` over `Fin N`.
- Lemma 6.1 expresses the original `d² log(n+1)=o(n)` regime and (2^{-n/2+o(n)}) comparable-region fraction by uniform positive epsilon/delta thresholds, with *both* lower and upper bounds. It chooses the prescribed antichain and preset before quantifying the arbitrary free incomparable antichain and fractional monotone table. It retains the original preset and strict upper/lower region conditions, fractionality only in the free set, freely fillable values, integer moments, and Boolean completion preserving every moment and every value outside the union of free and reserved points. The construction uses the actual arbitrary-degree switch and greedily separated paired-coordinate codes, followed by minimizing fractional columns and exact integer correction in increasing degree. The auxiliary Python checks for degrees 0 through 5 are independent supplementary certificates and are not used as Lean assumptions.

The final unnumbered nonsymmetric-target application is also an auxiliary proved result (`R572.actual_nonsymmetric_realization`); it is not an additional numbered Comparator target. All five public statements are copied unchanged between Challenge and Solution.
