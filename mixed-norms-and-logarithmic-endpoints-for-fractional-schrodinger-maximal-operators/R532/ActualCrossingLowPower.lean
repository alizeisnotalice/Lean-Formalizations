module
public import R532.ActualCrossingLowPacket

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Real exact envelope, with a measurable representative only inside
the convolution integral. Reflection/translation preserve null sets. -/
theorem actualEnvelope_measurable_convolution {E:ℝ→ℝ}(hE:Integrable E)(hP:∀x,0≤E x)
    (f:SchwartzMap ℝ ℂ):
    ∃K:ℝ→ℂ,Measurable K∧(∫⁻x,‖K x‖ₑ)=ENNReal.ofReal (∫x,E x)∧
      ∀x,ENNReal.ofReal (∫y,E (x-y)*‖f y‖)=‖∫y,K (x-y)*(‖f y‖:ℂ)‖ₑ:=by
  let M:=hE.aestronglyMeasurable.mk E
  let K:ℝ→ℂ:=fun x=>((|M x|:ℝ):ℂ)
  have hM:Measurable M:=hE.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEq:K=ᵐ[volume]fun x=>(E x:ℂ):=by
    filter_upwards [hE.aestronglyMeasurable.ae_eq_mk] with x hx
    unfold K M
    rw [←hx,abs_of_nonneg (hP x)]
  refine ⟨K,Complex.continuous_ofReal.measurable.comp hM.abs,?_ ,?_⟩
  · rw [ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ hP)]
    apply lintegral_congr_ae
    filter_upwards [hEq] with x hx
    rw [hx,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP x)]
  · intro x
    have hT:=((volume:Measure ℝ).measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hEq
    have hC:(∫y,K (x-y)*(‖f y‖:ℂ))=((∫y,E (x-y)*‖f y‖:ℝ):ℂ):=by
      rw [←integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hT] with y hy
      change K (x-y)=(E (x-y):ℂ) at hy
      rw [hy,Complex.ofReal_mul]
    rw [hC,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun y=>mul_nonneg (hP _) (norm_nonneg _))]

theorem actualEnvelope_maximal_power {α S p:ℝ}(hα:0<α)(hα1:α<1)(hS:0<S)(hp:1<p)
    (E:ℝ→ℝ)(hE:Integrable E)(hP:∀x,0≤E x)
    (hK:∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→‖actualFractionalKernel α S 0 0 0 t x‖≤E x∧
      ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α S 0 0 0 t x‖≤E x)
    (f:SchwartzMap ℝ ℂ):
    (∫⁻x,(actualEndpointMaximal α S 0 0 0 f x)^p)≤
      (ENNReal.ofReal (∫x,E x))^p*(∫⁻x,‖f x‖ₑ^p):=by
  obtain ⟨K,hKmeas,hKI,hC⟩:=actualEnvelope_measurable_convolution hE hP f
  have H:=lineConvolution_young K (fun y=>(‖f y‖:ℂ)) hKmeas
    (Complex.continuous_ofReal.measurable.comp f.continuous.norm.measurable) hp
  have he(y:ℝ):‖(‖f y‖:ℂ)‖ₑ=‖f y‖ₑ:=by rw [←ofReal_norm,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [hKI] at H
  simp_rw [he] at H
  refine (lintegral_mono fun x=>?_).trans H
  rw [←hC]
  exact ENNReal.rpow_le_rpow (actualEndpoint_maximal_envelope hα hα1 hS 0 0 0 x f hE hP hK) (by linarith)

theorem actualEnvelope_maximal_pointwise {α S:ℝ}(hα:0<α)(hα1:α<1)(hS:0<S)
    (E:ℝ→ℝ)(hE:Integrable E)(hP:∀x,0≤E x)
    (hK:∀t:ℝ,|t|≤1→∀x:ℝ,x≠0→‖actualFractionalKernel α S 0 0 0 t x‖≤E x∧
      ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α S 0 0 0 t x‖≤E x)
    (f:SchwartzMap ℝ ℂ){B:ℝ≥0∞}(hB:B≠⊤)(hf:∀y,‖f y‖ₑ≤B)(x:ℝ):
    actualEndpointMaximal α S 0 0 0 f x≤ENNReal.ofReal (∫y,E y)*B:=by
  have hM:∀y,‖f y‖≤B.toReal:=fun y=>by simpa only [toReal_eNorm] using ENNReal.toReal_mono hB (hf y)
  have hBound:(∫y,E (x-y)*‖f y‖)≤∫y,E (x-y)*B.toReal:=by
    apply integral_mono_of_nonneg (ae_of_all _ (fun y=>mul_nonneg (hP _) (norm_nonneg _)))
      ((actualEndpoint_reflected_integrable hE x).mul_const _)
    exact ae_of_all _ fun y=>mul_le_mul_of_nonneg_left (hM y) (hP _)
  rw [integral_mul_const,integral_sub_left_eq_self _ volume x] at hBound
  exact (actualEndpoint_maximal_envelope hα hα1 hS 0 0 0 x f hE hP hK).trans
    ((ENNReal.ofReal_le_ofReal hBound).trans_eq (by rw [ENNReal.ofReal_mul (integral_nonneg hP),ENNReal.ofReal_toReal hB]))

theorem actualCrossingLow_max_data {α s p:ℝ}(hα:0<α)(hα1:α<1)(hp:1<p):
    ∃C D:ℝ≥0∞,C≠⊤∧D≠⊤∧∀g:SchwartzMap ℝ ℂ,
      (let F:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
       ((∫⁻x,(F x)^p)≤C*(∫⁻x,‖g x‖ₑ^p))∧
       ∀x,(F x)^p≤D*(∫⁻y,‖g y‖ₑ^p)):=by
  let S:ℝ:=(1+α)/2
  have hS:0<S:=by dsimp [S];linarith
  obtain ⟨E,hE,hP,hK⟩:=actualEndpoint_common_envelope_power hα hα1
    (show α/2<S by dsimp [S];linarith) (show S<1 by dsimp [S];linarith) 0 0 0
  let K:=actualCrossingLowConvolutionKernel s S
  let A:=ENNReal.ofReal (∫x,E x)
  let C₁:=∫⁻x,‖K x‖ₑ
  let q:=p/(p-1)
  let D₁:=(∫⁻x,‖K x‖ₑ^q)^(1/q)
  have hp0:0<p:=by linarith
  have hq:0<q:=by unfold q;positivity
  have hC₁:C₁≠⊤:=ne_of_lt (hasFiniteIntegral_iff_eNorm.mp K.integrable.hasFiniteIntegral)
  have hM:=lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
    (K.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hq) volume).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at hM
  have hD₁:D₁≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hM.ne
  refine ⟨A^p*C₁^p,(A*D₁)^p,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hC₁),ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD₁),?_⟩
  intro g
  let f:=actualCrossingLowPacket s S g
  have hEq:actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)=actualEndpointMaximal α S 0 0 0 f:=by
    funext x;unfold actualRationalMax actualEndpointMaximal
    simp_rw [actualCrossingLowMultiplier_crosswalk α s S]
    rfl
  dsimp only
  rw [hEq]
  constructor
  · refine (actualEnvelope_maximal_power hα hα1 hS hp E hE hP hK f).trans ?_
    exact (mul_le_mul_right (actualCrossingLowPacket_power hp s S g) (A^p)).trans_eq (by rw [mul_assoc])
  · intro x
    let G:=∫⁻y,‖g y‖ₑ^p
    have hM':=lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
      (g.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp0) volume).eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at hM'
    have hG:G≠⊤:=hM'.ne
    have hB:D₁*G^(1/p)≠⊤:=ENNReal.mul_ne_top hD₁ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hG)
    have hf:∀y,‖f y‖ₑ≤D₁*G^(1/p):=actualCrossingLowPacket_sup hp s S g
    have H:=actualEnvelope_maximal_pointwise hα hα1 hS E hE hP hK f hB hf x
    refine (ENNReal.rpow_le_rpow H hp0.le).trans_eq ?_
    change (A*(D₁*G^(1/p)))^p=(A*D₁)^p*G
    rw [←mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,
      show (1/p)*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one]

end
end R532
