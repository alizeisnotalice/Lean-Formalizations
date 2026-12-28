# Statement alignment (v1)

Public source: https://hexagonmath.org/2612.08518v1. Exact mathematical text SHA-256: `66e948ea9e9b3537bc0d6bcd9049284730c23727bd3a365432941a03f4bd5893`.

| Original numbered assertion | Independent declaration(s) |
|---|---|
| Theorem 1.1, part (1), arbitrary Borel probability, ANC, no support bound | `PalomarR545.theorem_1_1_anc` |
| Theorem 1.1, part (2), compact probability for every decay exponent, same law all finite p, quantitative limsup | `theorem_1_1_decay_counterexample` |
| Theorem 1.1, part (2), projection Fourier Lp for any prescribed p₀>2, lift fails flattening | `theorem_1_1_projection_Lp_counterexample` |
| Theorem 1.1, part (3), full projection second moment with arbitrary small loss, fixed output q | `theorem_1_1_critical_endpoint` |
| Theorem 1.1, part (3), no smaller fixed p even compact L² probability density | `theorem_1_1_critical_sharpness` |
| Lemma 2.1, global perturbation and local extension | `lemma_2_1_local_perturbation`, `lemma_2_1_local_extension` |
| Proposition 3.1, actual positive grouping (finite and countably summable families) and explicit exponent | `proposition_3_1_grouped`, `proposition_3_1_grouped_countable` |
| Theorem 4.1, compact finite-type map, uniform choice of exponent before all support/derivative data | `theorem_4_1_compact_finite_map` |
| Theorem 5.1, uniform jets and derivative control, arbitrary noncompact ANC probability | `theorem_5_1_global_graph` |

The public facade uses actual Euclidean Lebesgue and Borel measures, the characteristic-function convention with 2π, coordinate-word derivatives, and actual linear operator determinants. Coordinate words enumerate all ordered partial derivatives through the finite order, with repetition harmless for the span. For C^k maps the ordered partial derivatives agree with the manuscript's multiindex derivatives. Ball conventions may be open or closed as specified in the source: the finite-order bounds use closed frequency balls, the main flattening/counterexample uses open balls, and the stronger closed bounds imply open bounds. The positive grouping theorem covers both finite families and countably summable nonnegative coefficient families, with the countable index type allowed to vary at each physical scale; the cited ambient ANC theorem is not assumed in the proof of the main results.

Independent local verification: accepted on the pinned toolchain. Two independent local clean source replays succeeded on the pinned toolchain. The first built all 217 Lean modules and audited 1,093 unique declarations (11 comparison targets and 1,082 auxiliary guards) using only standard axioms. Official sandboxed Comparator 0.2.0 accepted all six stages, both statement comparers and all four kernels. No remote registry entry or human peer review is claimed. Ancillary unnumbered converse/curvature/conditional transfer discussions are not separate comparison targets in this initial numbered-scope package.

The fixed critical exponent uses a different finite-time density argument from the manuscript's internal display (TT). The formal proof obtains a power of a logarithmic factor, then absorbs it into every prescribed positive power of the radius. It therefore proves precisely the numbered all-positive-loss endpoint with q = 2 + 4/d, not the stronger intermediate single-logarithm estimate. The positive ball smoothing and far-base estimates retain the original unrestricted Borel probability and full projection second-moment hypothesis. The ambient affine non-concentration flattening used in the numbered arguments is proved from actual additive-combinatorial source dependencies (including the independently checked R543 and R339 modules), rather than added as an axiom or unproved input to the main theorems.
