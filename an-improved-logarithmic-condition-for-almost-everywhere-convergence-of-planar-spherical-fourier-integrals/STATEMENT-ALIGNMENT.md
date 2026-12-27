# Statement alignment

[Public Hexagon 2612.02412v1](https://hexagonmath.org/2612.02412v1). The prior exact source and all 237 original modules are pinned at [PTZ-Lean 6415303a007f29f9d9bf29b6fb2a92765f855d12](https://github.com/alizeisnotalice/PTZ-Lean/tree/6415303a007f29f9d9bf29b6fb2a92765f855d12/Papers/an-improved-logarithmic-condition-for-almost-everywhere-convergence-of-planar-spherical-fourier-integrals). The comparison definitions use the standard Mathlib L² Plancherel transform and explicit inverse Fourier integrals `exp(2π i⟨x,ξ⟩)` over the physical frequency bands. All constants and squared inequalities are in equivalent extended-nonnegative integral form.

| Published result | Independent target (`PalomarQ24`) | Scope |
|---|---|---|
| Theorem 1.1, (1), p. 2 | `theorem_1_1` | Every ε>0, every j≥1, arbitrary L² unit annular data; all integers from 0 to 2^j inclusive. |
| Corollary 1.2, (2), p. 2 | `corollary_1_2` | Either global Fourier logarithmic energy or every compact C∞ localization with a common α>0; a.e. convergence through all real radii. |
| Proposition 2.1, (3), p. 2 | `proposition_2_1` | Each physical square has any separately chosen finite list of at most K mesh cutoffs, including empty lists and the endpoint. |
| Lemma 2.2, (4), p. 3 | `lemma_2_2` | All r>2, all equal-angle sectors and annular frequency functions, every finite strictly increasing mesh subsequence, first jump included. |
| Lemma 2.3, (5), p. 4 | `lemma_2_3` | Actual fixed smooth cutoffs supported strictly inside prescribed radial and angular intervals, unity on the given smaller intervals, and the common weighted angular-projection/lattice inverse-weight constant. |
| Proposition 3.1, (6), p. 5 | `proposition_3_1` | Arbitrary measurable spatial set satisfying each square density bound and every actual thin annulus within the unit annulus. |
| Lemma 5.1, p. 8 | `lemma_5_1` | Every L² function, dyadic positive radii, a.e. pointwise convergence. |
| Lemma 5.2, (13), p. 8 | `lemma_5_2` | Exact factor 8√2 T, all T>0, actual supremum over every real radius in every positive integer unit interval. |

The auxiliary manifest retains every original direct named proof query (716 occurrences, 682 distinct names), including the actual p=2 variation theorem, genuine Plancherel, support and measurability, and the original final numbered guards. The earlier formalization's source and mathematical acceptance are distinct from the migrated proof-replay result. No stronger all-p variation estimate or external review is asserted.
