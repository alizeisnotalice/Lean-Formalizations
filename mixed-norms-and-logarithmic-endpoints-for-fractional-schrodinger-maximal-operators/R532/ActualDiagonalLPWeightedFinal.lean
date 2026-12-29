module
public import R532.ActualDiagonalLPVaried
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section

def diagonalDyadicInverseWeight (χ:ℝ→ℂ)(b s:ℝ)(j:ℕ):ℝ→ℂ:=
    diagonalDyadicSymbol (diagonalWeightedCutoff χ ((2:ℝ)^j)⁻¹ b (-s/2)) j

theorem diagonalDyadicInverseWeight_exact (χ:ℝ→ℂ)(b s:ℝ)(j:ℕ)(ξ:ℝ):
    diagonalDyadicInverseWeight χ b s j ξ=
      (((2:ℝ)^j)^s:ℝ) • (diagonalDyadicSymbol χ j ξ*diagonalWeight 1 b (-s/2) ξ):=by
  let N:ℝ:=2^j
  have hN:0<N:=by dsimp[N];positivity
  have he:diagonalWeightBase N⁻¹ b (ξ/N)=(diagonalWeightBase 1 b ξ)/(N^2):=by
    unfold diagonalWeightBase
    field_simp [hN.ne'] <;> ring
  have H:diagonalWeightBase N⁻¹ b (ξ/N)^(-s/2)=
      N^s*diagonalWeightBase 1 b ξ^(-s/2):=by
    rw[he,Real.div_rpow (diagonalWeightBase_pos (by norm_num) b ξ).le (sq_nonneg N),
      ←Real.rpow_natCast_mul hN.le]
    norm_num
    rw[show (2:ℝ)*(-s/2)= -s by ring,Real.rpow_neg hN.le,div_inv_eq_mul,mul_comm]
  change χ (ξ/N)*((diagonalWeightBase N⁻¹ b (ξ/N)^(-s/2):ℝ):ℂ)=
    (N^s:ℝ) • (χ (ξ/N)*((diagonalWeightBase 1 b ξ^(-s/2):ℝ):ℂ))
  rw[H,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem diagonalWeighted_family_LP
    (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ){b:ℝ}(hb:0<b)
    (s p:ℝ)(hp:2≤p):
    ∃C:ℝ≥0∞,C≠⊤∧∀n:ℕ,∀f:LineL2,
      (∑i:Fin n,∫⁻x,‖diagonalSmoothProjection (diagonalDyadicInverseWeight χ b s i.val) f x‖ₑ^p)≤
      C*(∫⁻x,‖f x‖ₑ^p):=by
  obtain ⟨D,hD,L,hL,hB⟩:=diagonalWeightedCutoff_kernel_bound χ hs hSupp hb (-s/2)
  have ha (j:ℕ):((2:ℝ)^j)⁻¹∈Ioc (0:ℝ) 1:=⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  let P(n:ℕ):DiagonalLPFamily n:={
    χ:=fun i=>diagonalDyadicInverseWeight χ b s i.val
    smooth:=fun i=>diagonalDyadicSymbol_smooth _ (diagonalWeightedCutoff_smooth χ hs (ha i.val).1 b (-s/2)) i.val
    compact:=fun i=>diagonalDyadicSymbol_compact _ (diagonalWeightedCutoff_support χ hSupp _ b (-s/2)) i.val
    D:=D
    L:=L
    D_nonneg:=hD
    L_nonneg:=hL
    bd:=fun i ξ=>(hB _ (ha i.val)).1 _
    kernel:=fun i=>(diagonalDyadicSymbol_kernel _ i.val).le.trans (hB _ (ha i.val)).2 }
  let K:ℝ≥0∞:=3*(ENNReal.ofReal D)^(2:ℝ)
  have hK:K≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hOver (n:ℕ):∀ξ,∑i:Fin n,‖(P n).χ i ξ‖ₑ^(2:ℝ)≤K:=
    diagonalVariedSymbol_overlap n (fun i=>diagonalWeightedCutoff χ ((2:ℝ)^i.val)⁻¹ b (-s/2))
      (fun i=>diagonalWeightedCutoff_support χ hSupp _ b (-s/2)) D hD (fun i=>(hB _ (ha i.val)).1)
  by_cases h:p=2
  · subst p
    refine ⟨K,hK,?_⟩
    intro n f
    have H:=diagonalLPFamily_two (P n) f K (hOver n)
    rw[family_integral n _ (fun i=>(diagonalSmoothProjection_measurable ((P n).χ i)
      ((P n).smooth i).continuous.measurable ((P n).compact i) (P n).D (P n).D_nonneg ((P n).bd i) f).eNorm.pow_const _)] at H
    exact H
  let U:=2*max 1 L
  let C:ℝ≥0∞:=(ENNReal.ofReal U)^p*(ENNReal.ofReal p*(4*K)*ENNReal.ofReal (1/(p-2)))
  have hC:C≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) hK)) ENNReal.ofReal_ne_top)
  refine ⟨C,hC,?_⟩
  intro n f
  exact diagonalLPFamily_power (P n) p (lt_of_le_of_ne hp (Ne.symm h)) K (hOver n) f
end
end R532
