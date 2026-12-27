# Q20 · Statement alignment

The source is *A uniform upper bound for acute sets*, [Hexagon 2612.05506v1](https://hexagonmath.org/2612.05506v1). The [versioned abstract link](https://hexagonmath.org/abs/2612.05506v1) is embedded in the 16-page PDF. The table uses the printed page numbers. All declarations are in `PalomarQ20`.

| Printed result | Page | Lean declaration | Scope and conclusion |
|---|---:|---|---|
| Theorem 1.1 | 1 | `theorem_1_1` | For every integer dimension at least two, (1.1) with strict inequality and exact integer factors 2000 and 1999. |
| Lemma 2.1 | 3 | `lemma_2_1` | (2.4) for every subset, unit direction and real center. The three affine pieces of (2.3) define `spread`. |
| Lemma 2.2 | 4 | `lemma_2_2` | (2.6) for every directed matching and unit direction. The sum uses signed projections. |
| Lemma 2.3 | 4–5 | `lemma_2_3` | Both (2.10) for a subset and (2.11) for the uniform distribution over the entire set. The second moment in (2.9) uses an interval integral including the limiting case of mass one. |
| Proposition 3.1 | 5 | `proposition_3_1` | The aperture is below π/2 and the endpoint mass exceeds 1/2. Bound (3.1) holds throughout, with (3.2) conditional on aperture at most π/4. |
| Lemma 4.1 | 7 | `lemma_4_1` | At every exterior point the full collection (4.2) is a matching. Both expressions for the height in (4.3) agree, and both distance inequalities hold for each arrow. |
| Lemma 4.2 | 8 | `lemma_4_2` | All three assertions in (4.4) for nonnegative thresholds, plus the two distance-density statements below that display. |
| Proposition 5.1 | 9 | `proposition_5_1` | (5.1) for every positive translation scale. The deficit is one minus the mass of the set. |
| Proposition 6.1 | 10 | `proposition_6_1` | (6.4) for every pair of positive parameters under (3.6), with both terms (6.1)–(6.2), error (6.3) and the exact threshold (3.7). |

## Interpretation of the common assumptions

- The maximum in Theorem 1.1 is the supremum of extended natural cardinalities of all acute subsets of Euclidean space. Infinite sets would contribute infinity. A finite bound makes this supremum a maximum because the possible cardinalities form a nonempty set of integers. No finiteness or full-dimensionality premise is imposed on this theorem.
- In Sections 2–6, `Normalized` records the finite full-dimensional setup on pp. 2–3. Original acuteness uses the symmetric positive definite form represented by M. Projections in the new coordinates use the Euclidean inner product. The half difference of the convex hull is centrally symmetric, so the covariance condition is precisely the second-moment identity in every direction. A matching is a finite set of ordered pairs with all endpoints distinct, and its mass counts both endpoints.
- From Section 4 onward, `Packing` sets T to a positive scalar multiple of M and C to the image of the half difference. It enforces equality of area and volume. For k = d − 1, Mathlib's Hausdorff measure uses diameter to the power k. Multiplication by the Euclidean k-ball volume divided by 2^k gives Euclidean surface units. The volume measure and the surface measure are each divided by the volume of C.
- The tangent radius takes the supremum over admissible balls along outward supporting unit normals. The normal is unique on facet interiors, which carry the surface law. The two distance laws are stated as equalities of pushforward measures with measures having the indicated densities on the nonnegative ray. The exterior density bound holds almost everywhere there.
- Page 7 introduces (3.6) for the contradiction in the proof of Theorem 1.1. Lemmas 4.1 and 4.2 and Proposition 5.1 state geometric and translation estimates without a local density restriction. They are formulated for the normalized packing, so they also apply in the contradiction argument. Proposition 6.1 explicitly invokes (3.6), encoded as the equivalent lower bound on the mass.
- The count covers named, numbered results. Other equation labels identify definitions and steps of arguments. Section 7 and Appendix A contain the concluding calculation and its implementation. Neither introduces another numbered theorem, lemma or proposition.

The independent Challenge intentionally leaves the comparison theorems open. The fixed original formalization has independently replayed all nine literal conclusions and the exact rational endgame. This migration preserves their proof scope; its distinct clean build and Comparator checks are recorded separately. No human or registry review is claimed.
