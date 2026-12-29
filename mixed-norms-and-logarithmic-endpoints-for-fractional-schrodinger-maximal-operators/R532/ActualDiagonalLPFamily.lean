module
public import R532.ActualDiagonalLPGeneral
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff BigOperators
noncomputable section

structure DiagonalLPFamily (n:ℕ) where
  χ : Fin n→ℝ→ℂ
  smooth : ∀i,ContDiff ℝ ∞ (χ i)
  compact : ∀i,HasCompactSupport (χ i)
  D : ℝ
  L : ℝ
  D_nonneg : 0≤D
  L_nonneg : 0≤L
  bd : ∀i ξ,‖χ i ξ‖≤D
  kernel : ∀i,(∫x,‖𝓕⁻ (χ i) x‖)≤L

variable {n:ℕ} (P:DiagonalLPFamily n)
theorem diagonalLPFamily_two (f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖P.χ i ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖diagonalSmoothProjection (P.χ z.1) f z.2‖ₑ^(2:ℝ)∂familyMeasure n)≤
      K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  rw[family_integral n _ (fun i=>(diagonalSmoothProjection_measurable (P.χ i)
    (P.smooth i).continuous.measurable (P.compact i) P.D P.D_nonneg (P.bd i) f).eNorm.pow_const _)]
  simp_rw[diagonalSmoothProjection_two _ (P.smooth _).continuous.measurable (P.compact _) P.D P.D_nonneg (P.bd _) f]
  have hm(i:Fin n):Measurable (fun ξ=>‖P.χ i ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ)):=
    ((P.smooth i).continuous.measurable.eNorm.pow_const _).mul
      ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _)
  rw[←lintegral_finsetSum' _ (fun i _=> (hm i).aemeasurable)]
  have hpoint(ξ:ℝ): (∑i:Fin n,‖P.χ i ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ))≤K*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ):=by
    rw[←Finset.sum_mul]
    exact mul_le_mul' (hK ξ) le_rfl
  apply (lintegral_mono hpoint).trans_eq
  rw[lintegral_const_mul _ ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _),lineFourier_two_energy]

def diagonalLPScale:ℝ:=2*max 1 P.L
theorem diagonalLPScale_ge:2≤diagonalLPScale P:=by unfold diagonalLPScale;linarith[le_max_left (1:ℝ) P.L]
def diagonalLPFamilyOp (f:LineL2)(z:Fin n×ℝ):ℂ:=
    diagonalSmoothProjection (P.χ z.1) f z.2/(diagonalLPScale P:ℂ)

theorem diagonalLPFamilyOp_measurable (f:LineL2):Measurable (diagonalLPFamilyOp P f):=by
  apply measurable_from_prod_countable_right
  intro i
  exact (diagonalSmoothProjection_measurable (P.χ i) (P.smooth i).continuous.measurable (P.compact i)
    P.D P.D_nonneg (P.bd i) f).div_const _

theorem diagonalLPFamilyOp_add (f g:LineL2)(z:Fin n×ℝ):
    diagonalLPFamilyOp P (f+g) z=diagonalLPFamilyOp P f z+diagonalLPFamilyOp P g z:=by
  unfold diagonalLPFamilyOp
  rw[diagonalSmoothProjection_add _ (P.smooth z.1).continuous.measurable (P.compact z.1)
    P.D P.D_nonneg (P.bd z.1),add_div]

theorem diagonalLPFamilyOp_low (f:LineL2){t:ℝ}(ht:0<t)(z:Fin n×ℝ):
    ‖diagonalLPFamilyOp P (amplitudeLow f t) z‖≤t/2:=by
  unfold diagonalLPFamilyOp
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[diagonalLPScale_ge P]:0≤diagonalLPScale P)]
  apply (div_le_iff₀ (by linarith[diagonalLPScale_ge P]:0<diagonalLPScale P)).mpr
  have H:=diagonalSmoothProjection_Linf (P.χ z.1) (P.smooth z.1) (P.compact z.1)
    (amplitudeLow f t) t P.L ht.le P.L_nonneg (P.kernel z.1) (amplitudeLow_bound f t ht.le) z.2
  unfold diagonalLPScale
  exact H.trans (by nlinarith[mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) P.L) ht.le])

theorem diagonalLPFamilyOp_two (f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖P.χ i ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖diagonalLPFamilyOp P f z‖ₑ^(2:ℝ)∂familyMeasure n)≤K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  apply (lintegral_mono ?_).trans (diagonalLPFamily_two P f K hK)
  intro z
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw[←ofReal_norm,←ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold diagonalLPFamilyOp
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[diagonalLPScale_ge P]:0≤diagonalLPScale P)]
  exact div_le_self (norm_nonneg _) (by linarith[diagonalLPScale_ge P])

theorem diagonalLPFamily_power (p:ℝ)(hp:2<p)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖P.χ i ξ‖ₑ^(2:ℝ)≤K)(f:LineL2):
    (∑i:Fin n,∫⁻x,‖diagonalSmoothProjection (P.χ i) f x‖ₑ^p)≤
      ((ENNReal.ofReal (diagonalLPScale P))^p*(ENNReal.ofReal p*(4*K)*ENNReal.ofReal (1/(p-2))))*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=high_only_interpolation (familyMeasure n) (diagonalLPFamilyOp P)
    (diagonalLPFamilyOp_measurable P) (diagonalLPFamilyOp_add P) (q:=2) (p:=p) (by norm_num) hp K
    (fun f=>diagonalLPFamilyOp_two P f K hK) (fun f t ht z=>diagonalLPFamilyOp_low P f ht z) f
  have hC:0<diagonalLPScale P:=by linarith[diagonalLPScale_ge P]
  have hpow(z:Fin n×ℝ):‖diagonalSmoothProjection (P.χ z.1) f z.2‖ₑ^p=
      (ENNReal.ofReal (diagonalLPScale P))^p*‖diagonalLPFamilyOp P f z‖ₑ^p:=by
    rw[←ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
    congr 1
    rw[←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_mul hC.le]
    congr 1
    unfold diagonalLPFamilyOp
    rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le,mul_div_cancel₀ _ hC.ne']
  rw[←family_integral n _ (fun i=>(diagonalSmoothProjection_measurable (P.χ i)
    (P.smooth i).continuous.measurable (P.compact i) P.D P.D_nonneg (P.bd i) f).eNorm.pow_const p)]
  simp_rw[hpow]
  rw[lintegral_const_mul _ ((diagonalLPFamilyOp_measurable P f).eNorm.pow_const p)]
  apply (mul_le_mul' le_rfl H).trans_eq
  simp [show (2:ℝ≥0∞)^2=4 by norm_num,mul_assoc]
end
end R532
