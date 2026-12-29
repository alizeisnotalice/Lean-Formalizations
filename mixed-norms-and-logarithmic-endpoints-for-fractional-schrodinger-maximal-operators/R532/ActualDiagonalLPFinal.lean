module
public import R532.ActualDiagonalLPDyadic
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section

def diagonalDyadicLPFamily (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(n:ℕ):DiagonalLPFamily n where
  χ i:=diagonalDyadicSymbol χ i.val
  smooth i:=diagonalDyadicSymbol_smooth χ hs i.val
  compact i:=diagonalDyadicSymbol_compact χ hSupp i.val
  D:=D
  L:=∫x,‖𝓕⁻ χ x‖
  D_nonneg:=hD
  L_nonneg:=integral_nonneg fun _=>norm_nonneg _
  bd i ξ:=hB _
  kernel i:=(diagonalDyadicSymbol_kernel χ i.val).le

theorem diagonal_dyadic_LP (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(p:ℝ)(hp:2≤p):
    ∃C:ℝ≥0∞,C≠⊤∧∀n:ℕ,∀f:LineL2,
      (∑i:Fin n,∫⁻x,‖diagonalSmoothProjection (diagonalDyadicSymbol χ i.val) f x‖ₑ^p)≤
      C*(∫⁻x,‖f x‖ₑ^p):=by
  let K:ℝ≥0∞:=3*(ENNReal.ofReal D)^(2:ℝ)
  have hK:K≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  by_cases h:p=2
  · subst p
    refine ⟨K,hK,?_⟩
    intro n f
    let P:=diagonalDyadicLPFamily χ hs hSupp D hD hB n
    have H:=diagonalLPFamily_two P f K (diagonalDyadicSymbol_overlap χ hSupp D hD hB n)
    rw[family_integral n _ (fun i=>(diagonalSmoothProjection_measurable (P.χ i)
      (P.smooth i).continuous.measurable (P.compact i) P.D P.D_nonneg (P.bd i) f).eNorm.pow_const _)] at H
    exact H
  let U:=2*max 1 (∫x,‖𝓕⁻ χ x‖)
  let C:ℝ≥0∞:=(ENNReal.ofReal U)^p*(ENNReal.ofReal p*(4*K)*ENNReal.ofReal (1/(p-2)))
  have hC:C≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) hK)) ENNReal.ofReal_ne_top)
  refine ⟨C,hC,?_⟩
  intro n f
  let P:=diagonalDyadicLPFamily χ hs hSupp D hD hB n
  exact diagonalLPFamily_power P p (lt_of_le_of_ne hp (Ne.symm h)) K
    (diagonalDyadicSymbol_overlap χ hSupp D hD hB n) f
end
end R532
