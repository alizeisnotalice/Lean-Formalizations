module
public import R604.ActualSmoothCutoff

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter FourierTransform Complex
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff Convolution
noncomputable section

theorem smoothMainCutoff_even (x:ℝ):smoothMainCutoff (-x)=smoothMainCutoff x:=by
  simp only [smoothMainCutoff,SchwartzMap.smul_apply,rawSmoothMainCutoff_apply]
  congr 1
  rw [←(volume:Measure ℝ).measurePreserving_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
  congr with t
  simp only [MeasurableEquiv.neg_apply,smoothSeed_even]
  rw [show -x - -t= -(x-t) by ring,smoothSeed_even]

theorem smoothSeed_inverse_re (x:ℝ):
    ((𝓕⁻ smoothSeed) x).re=∫t,Real.cos (2*Real.pi*t*x)*smallCutoffBump t:=by
  rw [←SchwartzMap.fourierInv_coe,lineFourierInv_function]
  have hI:Integrable (fun t:ℝ=>linePhase t x*smoothSeed t):=by
    apply smoothSeed.integrable.mono
    · exact (show Continuous (fun t:ℝ=>linePhase t x*smoothSeed t) by unfold linePhase;fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t=>by simp [norm_mul,linePhase_norm])
  change RCLike.re (∫s:ℝ,linePhase s x*smoothSeed s)=_
  rw [←integral_re hI]
  change (∫s:ℝ,(linePhase s x*smoothSeed s).re)=_
  apply integral_congr_ae
  filter_upwards [] with t
  simp [linePhase,smoothSeed_value,Complex.mul_re,Complex.exp_re]

theorem smoothSeed_inverse_im (x:ℝ):
    ((𝓕⁻ smoothSeed) x).im=0:=by
  rw [←SchwartzMap.fourierInv_coe,lineFourierInv_function]
  have hI:Integrable (fun t:ℝ=>linePhase t x*smoothSeed t):=by
    apply smoothSeed.integrable.mono
    · exact (show Continuous (fun t:ℝ=>linePhase t x*smoothSeed t) by unfold linePhase;fun_prop).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t=>by simp [norm_mul,linePhase_norm])
  change RCLike.im (∫s:ℝ,linePhase s x*smoothSeed s)=_
  rw [←integral_im hI]
  change (∫s:ℝ,(linePhase s x*smoothSeed s).im)=_
  let F:=fun t:ℝ=>Real.sin (2*Real.pi*t*x)*smallCutoffBump t
  have hEq:∀t,(linePhase t x*smoothSeed t).im=F t:=by
    intro t
    simp [F,linePhase,smoothSeed_value,Complex.mul_im,Complex.exp_im]
  simp_rw [hEq]
  have hOdd:∀t,F (-t)= -F t:=by
    intro t
    unfold F
    rw [smallCutoffBump.neg,show 2*Real.pi*(-t)*x= -(2*Real.pi*t*x) by ring,Real.sin_neg,neg_mul]
  have H:∫t,F (-t)=∫t,F t:=
    (volume:Measure ℝ).measurePreserving_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding _
  simp_rw [hOdd,integral_neg] at H
  linarith

theorem smoothSeed_inverse_re_lower {x:ℝ} (hx:|x|≤1):
    smoothSeedMass/2≤((𝓕⁻ smoothSeed) x).re:=by
  rw [smoothSeed_inverse_re]
  have hI:Integrable (fun t:ℝ=>Real.cos (2*Real.pi*t*x)*smallCutoffBump t):=by
    apply smallCutoffBump.integrable.mono
    · exact (show Continuous (fun t:ℝ=>Real.cos (2*Real.pi*t*x)*smallCutoffBump t) by fun_prop).aestronglyMeasurable
    · filter_upwards [] with t
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have hMono:∀t:ℝ,(1/2:ℝ)*smallCutoffBump t≤Real.cos (2*Real.pi*t*x)*smallCutoffBump t:=by
    intro t
    by_cases ht:1/8≤|t|
    · rw [smallCutoffBump.zero_of_le_dist (by simpa [Real.dist_eq,smallCutoffBump] using ht),mul_zero,mul_zero]
    · have hAng:|2*Real.pi*t*x|≤Real.pi/3:=by
        simp only [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos Real.pi_pos]
        have H:=mul_le_mul (le_of_lt (lt_of_not_ge ht)) hx (abs_nonneg x) (by norm_num:0≤(1/8:ℝ))
        calc
          2*Real.pi*|t| * |x|=2*Real.pi*(|t| * |x|):=by ring
          _≤2*Real.pi*(1/8*1):=mul_le_mul_of_nonneg_left H (by positivity)
          _≤Real.pi/3:=by linarith [Real.pi_pos]
      have hCos:1/2≤Real.cos (2*Real.pi*t*x):=by
        rw [←Real.cos_abs,←Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hAng
      exact mul_le_mul_of_nonneg_right hCos (smallCutoffBump.nonneg' t)
  have H:=integral_mono (smallCutoffBump.integrable.const_mul (1/2:ℝ)) hI hMono
  rw [integral_const_mul] at H
  unfold smoothSeedMass
  linarith

theorem smoothMainCutoff_inverse_formula (x:ℝ):
    (𝓕⁻ smoothMainCutoff) x=(smoothSeedSquareMass⁻¹:ℂ)*((𝓕⁻ smoothSeed) x)^2:=by
  have hRaw: (𝓕⁻ rawSmoothMainCutoff) x=((𝓕⁻ smoothSeed) x)^2:=by
    rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,SchwartzMap.fourier_coe,
      rawSmoothMainCutoff,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,pow_two]
    rw [←SchwartzMap.fourier_coe,←Real.fourierInv_eq_fourier_neg,SchwartzMap.fourierInv_coe]
    rfl
  rw [smoothMainCutoff,FourierTransform.fourierInv_smul,SchwartzMap.smul_apply,hRaw,smul_eq_mul]

theorem smoothMainCutoff_inverse_nonnegative (x:ℝ):
    ((𝓕⁻ smoothMainCutoff) x).im=0∧0≤((𝓕⁻ smoothMainCutoff) x).re:=by
  have hSeed:(𝓕⁻ smoothSeed) x=(((𝓕⁻ smoothSeed) x).re:ℂ):=by
    apply Complex.ext <;> simp [smoothSeed_inverse_im]
  rw [smoothMainCutoff_inverse_formula,hSeed,←Complex.ofReal_pow,←Complex.ofReal_inv,←Complex.ofReal_mul]
  simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
  positivity [smoothSeedSquareMass_pos]

theorem smoothMainCutoff_inverse_lower {x:ℝ} (hx:|x|≤1):
    (smoothSeedMass/2)^2/smoothSeedSquareMass≤((𝓕⁻ smoothMainCutoff) x).re:=by
  have hSeed:(𝓕⁻ smoothSeed) x=(((𝓕⁻ smoothSeed) x).re:ℂ):=by
    apply Complex.ext <;> simp [smoothSeed_inverse_im]
  rw [smoothMainCutoff_inverse_formula,hSeed,←Complex.ofReal_pow,←Complex.ofReal_inv,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity [smoothSeedMass_pos]) (smoothSeed_inverse_re_lower hx) 2)
    (inv_nonneg.mpr smoothSeedSquareMass_pos.le)

/-- Actual positive inverse Fourier cutoff with the manuscript's
compact support, evenness, normalization and a strictly positive
physical lower bound on the whole closed interval [-1,1]. -/
theorem actual_smooth_cutoff:
    ∃c:ℝ,0<c∧smoothMainCutoff 0=1∧(∀x,smoothMainCutoff (-x)=smoothMainCutoff x)∧
      (∀x,1 < |x|→smoothMainCutoff x=0)∧
      (∀x,((𝓕⁻ smoothMainCutoff) x).im=0∧0≤((𝓕⁻ smoothMainCutoff) x).re)∧
      (∀x,|x|≤1→c≤((𝓕⁻ smoothMainCutoff) x).re):=
  ⟨(smoothSeedMass/2)^2/smoothSeedSquareMass,by positivity [smoothSeedMass_pos,smoothSeedSquareMass_pos],
    smoothMainCutoff_one,smoothMainCutoff_even,smoothMainCutoff_zero,
    smoothMainCutoff_inverse_nonnegative,fun _=>smoothMainCutoff_inverse_lower⟩

end
end R604
