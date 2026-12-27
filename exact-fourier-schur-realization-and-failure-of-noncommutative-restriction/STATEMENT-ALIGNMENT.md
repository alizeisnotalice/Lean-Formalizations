# Exact Fourier–Schur realization and failure of noncommutative restriction

[Hexagon 2612.07739v1](https://hexagonmath.org/2612.07739v1) · [PDF](https://hexagonmath.org/pdf/2612.07739v1) · Namespace `PalomarR407`

- Public PDF SHA-256 `6d4d4eb291ba8aa9552fd421f113305a00c3e66de2fe1153dc8e30dbdc13214e`
- Source TeX SHA-256 `c1405f95970d265462ebc0413b4736d948823f87332363606f6ad361a33b7ff1`

Write G = M_d(ℝ) ⋊ Γ with the left matrix action and Lebesgue times counting measure. Unless otherwise indicated, d ≥ 2, Γ is a closed discrete subgroup of SL_d(ℝ), and 1 < p < ∞.

| Paper | Lean target | Scope |
|---|---|---|
| Theorem 1.1, p. 1 | `exact_realization` | An ordinary bounded Schur multiplier extends by ignoring the matrix coordinate. Both norms agree with their Schur counterparts, allowing infinite cb norms. A bounded continuous extension with finite cb norm exists exactly for finite Schur cb norm. The constant extension then attains the infimum. |
| Corollary 1.2, pp. 1–2 | `failure` | The given integral generators in SL₂(ℝ) freely generate a closed discrete subgroup. G is second-countable with smooth group operations in Euclidean component charts and two-sided Haar measure. The zero-coordinate copy is closed and discrete. One phase i raised to reduced word length has finite ambient cb norm and infinite ordinary restriction norm for every p ≠ 2 in range. |
| Theorem 1.3, p. 2 | `local_overlap` | For every nonempty finite F, δ equals the supremal common fraction and the reciprocal infimal expansion by F⁻¹ over nonempty finite sets. For integer R ≥ 0, δ(B_R) = 3^(−R), c(B_R) = 3^(−R/2), and c(Γ) = 0. |
| Lemma 2.1, p. 3 | `fundamental_domain` | A positive σ-finite Borel transversal in GL_d(ℝ) gives the measure-preserving measurable equivalence (x,t) ↦ t⁻ᵀx. |
| Proposition 3.1, p. 4 | `trace_identification` | For each such domain and every positive matrix size, the partial Fourier unitary identifies the algebra with the bounded fields, preserves the positive trace and gives an onto isometry for all 1 ≤ p < ∞. |
| Remark 4.1, p. 6 | `remark_4_1` | For the pairs in Theorem 1.1, the cb restriction inequality and the reverse Fourier–Schur inequality on Γ hold for exactly the same finite nonnegative constants. Their optimal constants agree. |

`fourier` tests continuous compactly supported convolution kernels of finite Lᵖ norm. `schur` tests finite corners with symbol m(ts⁻¹). Both cb norms use all positive sizes and unnormalized trace. `InVN` uses the commutant of right translations. The Plancherel weight uses L² kernels for positive square roots. Orbit coordinates use the negative 2π character and retain the multiplicity index. Completion is expressed by lifting Cauchy representatives in both directions and preserving limiting distances.

Overlap uses shrinking measurable symmetric relatively compact neighborhoods. The geometric modulus gives no assertion of an optimal restriction norm. For Remark 4.1, `restrictionBounds` tests all bounded continuous ambient symbols of finite cb Fourier norm. The set `reverseBounds` tests every subgroup symbol of finite cb Schur norm. Both infima use the extended nonnegative reals, with value infinity if no finite estimate exists. The compact-kernel characterization of a bounded extension is implicit in the choice of norm.
