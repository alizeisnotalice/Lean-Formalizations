module
public import R532.ActualAnnularSmoothFamily

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform Finset
open scoped ENNReal NNReal FourierTransform BigOperators Classical
noncomputable section

theorem lineVariableFamily_two {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ)(hr:∀i,0<r i)(f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) (r i) ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖lineSmoothOperator (a z.1) (r z.1) f z.2‖ₑ^(2:ℝ)∂familyMeasure n)≤K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  rw[family_integral n _ (fun i=>(lineSmoothOperator_measurable (a:=a i) (hr i) f).eNorm.pow_const _)]
  simp_rw[lineSmoothOperator_two_energy (hr _)]
  have hm(i:Fin n):Measurable (fun ξ=>‖lineCutoff (a i) (r i) ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ)):=
    ((lineCutoff_smooth (a i) (r i)).continuous.measurable.eNorm.pow_const _).mul
      ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _)
  rw[←lintegral_finsetSum' _ (fun i _=> (hm i).aemeasurable)]
  have hpoint(ξ:ℝ): (∑i:Fin n,‖lineCutoff (a i) (r i) ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ))≤K*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ):=by
    rw[←Finset.sum_mul]
    exact mul_le_mul' (hK ξ) le_rfl
  apply (lintegral_mono hpoint).trans_eq
  rw[lintegral_const_mul _ ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _),lineFourier_two_energy]

def lineVariableFamily (a:Fin n→ℝ)(r:Fin n→ℝ)(f:LineL2)(z:Fin n×ℝ):ℂ:=
    lineSmoothOperator (a z.1) (r z.1) f z.2/(smoothScale:ℂ)

theorem lineVariableFamily_measurable {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ)(hr:∀i,0<r i)(f:LineL2):
    Measurable (lineVariableFamily a r f):=by
  apply measurable_from_prod_countable_right
  intro i
  exact (lineSmoothOperator_measurable (a:=a i) (hr i) f).div_const _

theorem lineVariableFamily_add {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ)(hr:∀i,0<r i)(f g:LineL2)(z:Fin n×ℝ):
    lineVariableFamily a r (f+g) z=lineVariableFamily a r f z+lineVariableFamily a r g z:=by
  unfold lineVariableFamily
  rw[lineSmoothOperator_add (hr z.1),add_div]

theorem lineVariableFamily_low {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ)(hr:∀i,0<r i)(f:LineL2){t:ℝ}(ht:0<t)(z:Fin n×ℝ):
    ‖lineVariableFamily a r (amplitudeLow f t) z‖≤t/2:=by
  unfold lineVariableFamily
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[smoothScale_ge]:0≤smoothScale)]
  apply (div_le_iff₀ (by linarith[smoothScale_ge]:0<smoothScale)).mpr
  have H:=lineSmoothOperator_Linf (a:=a z.1) (hr z.1) ht.le (amplitudeLow f t) (amplitudeLow_bound f t ht.le) z.2
  unfold smoothScale
  exact H.trans (by nlinarith[mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) annularKernelL1.toReal) ht.le])

theorem lineVariableFamily_two_normalized {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ)(hr:∀i,0<r i)(f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) (r i) ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖lineVariableFamily a r f z‖ₑ^(2:ℝ)∂familyMeasure n)≤K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  apply (lintegral_mono ?_).trans (lineVariableFamily_two a r hr f K hK)
  intro z
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw[←ofReal_norm,←ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold lineVariableFamily
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[smoothScale_ge]:0≤smoothScale)]
  exact div_le_self (norm_nonneg _) (by linarith[smoothScale_ge])

theorem variable_family_Lp {n:ℕ}(a:Fin n→ℝ)(r:Fin n→ℝ){p:ℝ}(hr:∀i,0<r i)(hp:2<p)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) (r i) ξ‖ₑ^(2:ℝ)≤K)(f:LineL2):
    (∑i:Fin n,∫⁻x,‖lineSmoothOperator (a i) (r i) f x‖ₑ^p)≤
      ((ENNReal.ofReal smoothScale)^p*(ENNReal.ofReal p*(4*K)*ENNReal.ofReal (1/(p-2))))*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=high_only_interpolation (familyMeasure n) (lineVariableFamily a r)
    (lineVariableFamily_measurable a r hr) (lineVariableFamily_add a r hr) (q:=2) (p:=p) (by norm_num) hp K
    (fun f=>lineVariableFamily_two_normalized a r hr f K hK) (fun f t ht z=>lineVariableFamily_low a r hr f ht z) f
  have hC:0<smoothScale:=by linarith[smoothScale_ge]
  have hpow(z:Fin n×ℝ):‖lineSmoothOperator (a z.1) (r z.1) f z.2‖ₑ^p=
      ENNReal.ofReal smoothScale^p*‖lineVariableFamily a r f z‖ₑ^p:=by
    rw[←ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
    congr 1
    rw[←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_mul hC.le]
    congr 1
    unfold lineVariableFamily
    rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le,mul_div_cancel₀ _ hC.ne']
  rw[←family_integral n _ (fun i=>(lineSmoothOperator_measurable (a:=a i) (hr i) f).eNorm.pow_const p)]
  simp_rw[hpow]
  rw[lintegral_const_mul _ ((lineVariableFamily_measurable a r hr f).eNorm.pow_const p)]
  apply (mul_le_mul' le_rfl H).trans_eq
  simp [show (2:ℝ≥0∞)^2=4 by norm_num,mul_assoc]

end
end R532.CFJLZSelection
