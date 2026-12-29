module
public import R532.ActualEndpointMaximal
public import Mathlib.Analysis.Convolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- The convolution identity can use a nonsharp cutoff envelope; the
actual operator upper bound may use a different, sharp envelope of the
true kernel. -/
theorem actualEndpoint_maximal_full_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ x:ℝ)(f:SchwartzMap ℝ ℂ)
    {D E:ℝ→ℝ}(hD:Integrable D)(hDpos:∀x,0≤D x)(hE:Integrable E)(hEpos:∀x,0≤E x)
    (hTrunc:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→∀M≥1,
      ‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤D r)
    (hFull:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→‖actualFractionalKernel α s γ κ τ t r‖≤E r):
    actualEndpointMaximal α s γ κ τ f x≤ENNReal.ofReal (∫y,E (x-y)*‖f y‖):=by
  unfold actualEndpointMaximal
  apply iSup_le
  intro q
  let t:=actualEndpointTime (q:ℝ)
  have ht:=actualEndpointTime_abs (q:ℝ)
  change ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t x f‖≤_
  apply ENNReal.ofReal_le_ofReal
  rw [actualEndpoint_convolution hα hα1 hs ht γ κ τ x f hD hDpos (hTrunc t ht)]
  exact (actualEndpoint_kernel_bound_integral hα hα1 hs ht γ κ τ x f hE hEpos (hFull t ht)).2

theorem actualEndpointEnvelope_convolution_integral (f:SchwartzMap ℝ ℂ)
    {E:ℝ→ℝ}(hE:Integrable E):
    Integrable (fun x=>∫y,E (x-y)*‖f y‖) ∧
      (∫x,∫y,E (x-y)*‖f y‖)=(∫x,E x)*(∫y,‖f y‖):=by
  let L:ℝ→L[ℝ]ℝ→L[ℝ]ℝ:=ContinuousLinearMap.lsmul ℝ ℝ
  let F:ℝ→ℝ:=fun y=>‖f y‖
  have he:(fun x=>∫y,E (x-y)*‖f y‖)=(F ⋆[L,volume] E):=by
    funext x
    rw [MeasureTheory.convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by change E (x-y)*‖f y‖=‖f y‖*E (x-y);ring)
  rw [he]
  exact ⟨f.integrable.norm.integrable_convolution L hE,by
    rw [integral_convolution L f.integrable.norm hE]
    change (∫y,‖f y‖)*(∫x,E x)=_
    ring⟩

theorem actualEndpoint_strong_one {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ)
    {D E:ℝ→ℝ}(hD:Integrable D)(hDpos:∀x,0≤D x)(hE:Integrable E)(hEpos:∀x,0≤E x)
    (hTrunc:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→∀M≥1,
      ‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤D r)
    (hFull:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→‖actualFractionalKernel α s γ κ τ t r‖≤E r):
    (∫⁻ x,actualEndpointMaximal α s γ κ τ f x)≤
      ENNReal.ofReal (∫x,E x)*eLpNorm f 1 volume:=by
  obtain ⟨hI,hEq⟩:=actualEndpointEnvelope_convolution_integral f hE
  have hPos:∀x,0≤∫y,E (x-y)*‖f y‖:=fun x=>integral_nonneg (fun y=>mul_nonneg (hEpos _) (norm_nonneg _))
  calc
    _≤∫⁻ x,ENNReal.ofReal (∫y,E (x-y)*‖f y‖):=
      lintegral_mono (fun x=>actualEndpoint_maximal_full_envelope hα hα1 hs γ κ τ x f hD hDpos hE hEpos hTrunc hFull)
    _=ENNReal.ofReal ((∫x,E x)*(∫y,‖f y‖)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hPos),hEq]
    _=_:=by
      rw [ENNReal.ofReal_mul (integral_nonneg hEpos),eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal f.integrable.norm (ae_of_all _ (fun y=>norm_nonneg (f y)))]
      congr 1
      apply lintegral_congr
      intro y
      exact ofReal_norm _

theorem actualEndpoint_input_sup (f:SchwartzMap ℝ ℂ):
    eLpNorm f ∞ volume<⊤ ∧ ∀ᵐ y ∂(volume:Measure ℝ),‖f y‖≤(eLpNorm f ∞ volume).toReal:=by
  have h: eLpNormEssSup f volume<⊤:=
    eLpNormEssSup_lt_top_of_ae_bound (ae_of_all _ (fun y=>SchwartzMap.norm_le_seminorm ℝ f y))
  rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable]
  refine ⟨h,?_⟩
  filter_upwards [eNorm_ae_le_eLpNormEssSup (f:ℝ→ℂ) volume] with y hy
  have H:=ENNReal.toReal_mono h.ne hy
  simpa only [toReal_eNorm] using H

theorem actualEndpointEnvelope_sup_bound (f:SchwartzMap ℝ ℂ){E:ℝ→ℝ}
    (hE:Integrable E)(hPos:∀x,0≤E x)(x:ℝ):
    (∫y,E (x-y)*‖f y‖) ≤ (∫y,E y)*(eLpNorm f ∞ volume).toReal:=by
  obtain ⟨hFin,hF⟩:=actualEndpoint_input_sup f
  have hI:Integrable (fun y=>E (x-y)*(eLpNorm f ∞ volume).toReal):=
    (actualEndpoint_reflected_integrable hE x).mul_const _
  have hBound:(∫y,E (x-y)*‖f y‖)≤∫y,E (x-y)*(eLpNorm f ∞ volume).toReal:=by
    apply integral_mono_of_nonneg (ae_of_all _ (fun y=>mul_nonneg (hPos _) (norm_nonneg _))) hI
    filter_upwards [hF] with y hy
    exact mul_le_mul_of_nonneg_left hy (hPos _)
  rw [integral_mul_const,integral_sub_left_eq_self _ volume x] at hBound
  exact hBound

theorem actualEndpoint_strong_infty {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ)
    {D E:ℝ→ℝ}(hD:Integrable D)(hDpos:∀x,0≤D x)(hE:Integrable E)(hEpos:∀x,0≤E x)
    (hTrunc:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→∀M≥1,
      ‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤D r)
    (hFull:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→‖actualFractionalKernel α s γ κ τ t r‖≤E r):
    ∀x,actualEndpointMaximal α s γ κ τ f x≤ENNReal.ofReal (∫x,E x)*eLpNorm f ∞ volume:=by
  intro x
  obtain ⟨hFin,_⟩:=actualEndpoint_input_sup f
  apply (actualEndpoint_maximal_full_envelope hα hα1 hs γ κ τ x f hD hDpos hE hEpos hTrunc hFull).trans
  apply (ENNReal.ofReal_le_ofReal (actualEndpointEnvelope_sup_bound f hE hEpos x)).trans_eq
  rw [ENNReal.ofReal_mul (integral_nonneg hEpos),ENNReal.ofReal_toReal hFin.ne]

theorem actualEndpoint_strong_power {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:α/2<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃C:ℝ≥0∞,C<⊤∧∀f:SchwartzMap ℝ ℂ,
      ((∫⁻ x,actualEndpointMaximal α s γ κ τ f x)≤C*eLpNorm f 1 volume)∧
      (∀x,actualEndpointMaximal α s γ κ τ f x≤C*eLpNorm f ∞ volume):=by
  obtain ⟨E,hE,hP,hB⟩:=actualEndpoint_common_envelope_power hα hα1 hs hs1 γ κ τ
  exact ⟨ENNReal.ofReal (∫x,E x),ENNReal.ofReal_lt_top,fun f=>
    ⟨actualEndpoint_strong_one hα hα1 (by linarith) γ κ τ f hE hP hE hP (fun t ht r hr=>(hB t ht r hr).2)
      (fun t ht r hr=>(hB t ht r hr).1),
     actualEndpoint_strong_infty hα hα1 (by linarith) γ κ τ f hE hP hE hP (fun t ht r hr=>(hB t ht r hr).2)
      (fun t ht r hr=>(hB t ht r hr).1)⟩⟩

theorem actualEndpoint_strong_log {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ):
    ∃C:ℝ≥0∞,C<⊤∧∀f:SchwartzMap ℝ ℂ,
      ((∫⁻ x,actualEndpointMaximal α (α/2) γ 0 0 f x)≤C*eLpNorm f 1 volume)∧
      (∀x,actualEndpointMaximal α (α/2) γ 0 0 f x≤C*eLpNorm f ∞ volume):=by
  obtain ⟨E,hE,hP,hB⟩:=actualEndpoint_common_envelope_log hα hα1 hγ
  exact ⟨ENNReal.ofReal (∫x,E x),ENNReal.ofReal_lt_top,fun f=>
    ⟨actualEndpoint_strong_one hα hα1 (by positivity) γ 0 0 f hE hP hE hP (fun t ht r hr=>(hB t ht r hr).2)
      (fun t ht r hr=>(hB t ht r hr).1),
     actualEndpoint_strong_infty hα hα1 (by positivity) γ 0 0 f hE hP hE hP (fun t ht r hr=>(hB t ht r hr).2)
      (fun t ht r hr=>(hB t ht r hr).1)⟩⟩

end
end R532
