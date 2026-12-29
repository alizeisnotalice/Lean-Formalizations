module
public import R532.ActualAnnularHighInterpolation

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform Finset
open scoped ENNReal NNReal FourierTransform BigOperators Classical
noncomputable section

def familyMeasure (n:ℕ):Measure (Fin n×ℝ):=(Measure.count:Measure (Fin n)).prod volume

theorem family_integral (n:ℕ)(F:Fin n→ℝ→ℝ≥0∞)(hF:∀i,Measurable (F i)):
    (∫⁻z,F z.1 z.2∂familyMeasure n)=∑i:Fin n,∫⁻x,F i x:=by
  rw[familyMeasure,lintegral_prod _ (measurable_from_prod_countable_right hF).aemeasurable,
    lintegral_count,tsum_fintype]

theorem lineFourier_two_energy (f:LineL2):
    (∫⁻ξ,‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ))=(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  simp only[show (2:ℝ)=(2:ℕ) by norm_num,ENNReal.rpow_natCast]
  rw[lintegral_norm_nat_pow ((Lp.memLp (𝓕 f:LineL2)).integrable_norm_pow (by norm_num)),
    lintegral_norm_nat_pow ((Lp.memLp f).integrable_norm_pow (by norm_num)),←frequencyL2_norm_sq,
    ←frequencyL2_norm_sq,Lp.norm_fourier_eq]

theorem lineSmoothFamily_two {n:ℕ}(a:Fin n→ℝ){r:ℝ}(hr:0<r)(f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) r ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖lineSmoothOperator (a z.1) r f z.2‖ₑ^(2:ℝ)∂familyMeasure n)≤K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  rw[family_integral n _ (fun i=>(lineSmoothOperator_measurable (a:=a i) hr f).eNorm.pow_const _)]
  simp_rw[lineSmoothOperator_two_energy hr]
  have hm(i:Fin n):Measurable (fun ξ=>‖lineCutoff (a i) r ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ)):=
    ((lineCutoff_smooth (a i) r).continuous.measurable.eNorm.pow_const _).mul
      ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _)
  rw[←lintegral_finsetSum' _ (fun i _=> (hm i).aemeasurable)]
  have hpoint(ξ:ℝ): (∑i:Fin n,‖lineCutoff (a i) r ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ))≤K*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ):=by
    rw[←Finset.sum_mul]
    exact mul_le_mul' (hK ξ) le_rfl
  apply (lintegral_mono hpoint).trans_eq
  rw[lintegral_const_mul _ ((Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable.eNorm.pow_const _),lineFourier_two_energy]

def smoothScale:ℝ:=2*max 1 annularKernelL1.toReal

theorem smoothScale_ge:2≤smoothScale:=by unfold smoothScale;linarith[le_max_left (1:ℝ) annularKernelL1.toReal]

def lineSmoothFamily (a:Fin n→ℝ)(r:ℝ)(f:LineL2)(z:Fin n×ℝ):ℂ:=
    lineSmoothOperator (a z.1) r f z.2/(smoothScale:ℂ)

theorem lineSmoothFamily_measurable {n:ℕ}(a:Fin n→ℝ){r:ℝ}(hr:0<r)(f:LineL2):
    Measurable (lineSmoothFamily a r f):=by
  apply measurable_from_prod_countable_right
  intro i
  exact (lineSmoothOperator_measurable (a:=a i) hr f).div_const _

theorem lineSmoothFamily_add {n:ℕ}(a:Fin n→ℝ){r:ℝ}(hr:0<r)(f g:LineL2)(z:Fin n×ℝ):
    lineSmoothFamily a r (f+g) z=lineSmoothFamily a r f z+lineSmoothFamily a r g z:=by
  unfold lineSmoothFamily
  rw[lineSmoothOperator_add hr,add_div]

theorem lineSmoothFamily_low {n:ℕ}(a:Fin n→ℝ){r:ℝ}(hr:0<r)(f:LineL2){t:ℝ}(ht:0<t)(z:Fin n×ℝ):
    ‖lineSmoothFamily a r (amplitudeLow f t) z‖≤t/2:=by
  unfold lineSmoothFamily
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[smoothScale_ge]:0≤smoothScale)]
  apply (div_le_iff₀ (by linarith[smoothScale_ge]:0<smoothScale)).mpr
  have H:=lineSmoothOperator_Linf (a:=a z.1) hr ht.le (amplitudeLow f t) (amplitudeLow_bound f t ht.le) z.2
  unfold smoothScale
  exact H.trans (by nlinarith[mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) annularKernelL1.toReal) ht.le])

theorem lineSmoothFamily_two_normalized {n:ℕ}(a:Fin n→ℝ){r:ℝ}(hr:0<r)(f:LineL2)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) r ξ‖ₑ^(2:ℝ)≤K):
    (∫⁻z,‖lineSmoothFamily a r f z‖ₑ^(2:ℝ)∂familyMeasure n)≤K*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  apply (lintegral_mono ?_).trans (lineSmoothFamily_two a hr f K hK)
  intro z
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw[←ofReal_norm,←ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold lineSmoothFamily
  rw[norm_div,Complex.norm_real,Real.norm_of_nonneg (by linarith[smoothScale_ge]:0≤smoothScale)]
  exact div_le_self (norm_nonneg _) (by linarith[smoothScale_ge])

theorem smooth_family_Lp {n:ℕ}(a:Fin n→ℝ){r p:ℝ}(hr:0<r)(hp:2<p)(K:ℝ≥0∞)
    (hK:∀ξ,∑i:Fin n,‖lineCutoff (a i) r ξ‖ₑ^(2:ℝ)≤K)(f:LineL2):
    (∑i:Fin n,∫⁻x,‖lineSmoothOperator (a i) r f x‖ₑ^p)≤
      ((ENNReal.ofReal smoothScale)^p*(ENNReal.ofReal p*(4*K)*ENNReal.ofReal (1/(p-2))))*(∫⁻x,‖f x‖ₑ^p):=by
  have H:=high_only_interpolation (familyMeasure n) (lineSmoothFamily a r)
    (lineSmoothFamily_measurable a hr) (lineSmoothFamily_add a hr) (q:=2) (p:=p) (by norm_num) hp K
    (fun f=>lineSmoothFamily_two_normalized a hr f K hK) (fun f t ht z=>lineSmoothFamily_low a hr f ht z) f
  have hC:0<smoothScale:=by linarith[smoothScale_ge]
  have hpow(z:Fin n×ℝ):‖lineSmoothOperator (a z.1) r f z.2‖ₑ^p=
      ENNReal.ofReal smoothScale^p*‖lineSmoothFamily a r f z‖ₑ^p:=by
    rw[←ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
    congr 1
    rw[←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_mul hC.le]
    congr 1
    unfold lineSmoothFamily
    rw[norm_div,Complex.norm_real,Real.norm_of_nonneg hC.le,mul_div_cancel₀ _ hC.ne']
  rw[←family_integral n _ (fun i=>(lineSmoothOperator_measurable (a:=a i) hr f).eNorm.pow_const p)]
  simp_rw[hpow]
  rw[lintegral_const_mul _ ((lineSmoothFamily_measurable a hr f).eNorm.pow_const p)]
  apply (mul_le_mul' le_rfl H).trans_eq
  simp [show (2:ℝ≥0∞)^2=4 by norm_num,mul_assoc]

end
end R532.CFJLZSelection
