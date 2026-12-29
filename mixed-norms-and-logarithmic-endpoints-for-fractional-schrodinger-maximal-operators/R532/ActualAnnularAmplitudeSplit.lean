module
public import R532.ActualAnnularInterpolationLayer

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

def amplitudeHighSet (f:LineL2)(t:ℝ):Set ℝ:={x|t<‖f x‖}

theorem amplitudeHighSet_measurable (f:LineL2)(t:ℝ):MeasurableSet (amplitudeHighSet f t):=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm

def amplitudeHigh (f:LineL2)(t:ℝ):LineL2:=
  ((Lp.memLp f).indicator (amplitudeHighSet_measurable f t).nullMeasurableSet).toLp _

def amplitudeLow (f:LineL2)(t:ℝ):LineL2:=
  ((Lp.memLp f).indicator (amplitudeHighSet_measurable f t).compl.nullMeasurableSet).toLp _

theorem amplitudeHigh_ae (f:LineL2)(t:ℝ):(amplitudeHigh f t:ℝ→ℂ)=ᵐ[volume](amplitudeHighSet f t).indicator (f:ℝ→ℂ):=
  MemLp.coeFn_toLp _

theorem amplitudeLow_ae (f:LineL2)(t:ℝ):(amplitudeLow f t:ℝ→ℂ)=ᵐ[volume](amplitudeHighSet f t)ᶜ.indicator (f:ℝ→ℂ):=
  MemLp.coeFn_toLp _

theorem amplitudeSplit_add (f:LineL2)(t:ℝ):amplitudeHigh f t+amplitudeLow f t=f:=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (amplitudeHigh f t) (amplitudeLow f t),amplitudeHigh_ae f t,amplitudeLow_ae f t] with x hx hh hl
  rw[hx,Pi.add_apply,hh,hl]
  by_cases H:x∈amplitudeHighSet f t <;> simp[H]

theorem amplitudeHigh_power (f:LineL2)(t q:ℝ)(hq:0<q):
    (∫⁻x,‖amplitudeHigh f t x‖ₑ^q)=highPower volume f q t:=by
  unfold highPower
  apply lintegral_congr_ae
  filter_upwards [amplitudeHigh_ae f t] with x hx
  rw[hx]
  by_cases H:t<‖f x‖
  · simp[amplitudeHighSet,H]
  · simp[amplitudeHighSet,H,ENNReal.zero_rpow_of_pos hq]

theorem amplitudeLow_power (f:LineL2)(t q:ℝ)(hq:0<q):
    (∫⁻x,‖amplitudeLow f t x‖ₑ^q)=lowPower volume f q t:=by
  unfold lowPower
  apply lintegral_congr_ae
  filter_upwards [amplitudeLow_ae f t] with x hx
  rw[hx]
  by_cases H:t<‖f x‖
  · simp[amplitudeHighSet,H,not_le.mpr H,ENNReal.zero_rpow_of_pos hq]
  · simp[amplitudeHighSet,H,le_of_not_gt H]

theorem amplitudeLow_bound (f:LineL2)(t:ℝ)(ht:0≤t):
    ∀ᵐx∂volume,‖amplitudeLow f t x‖≤t:=by
  filter_upwards [amplitudeLow_ae f t] with x hx
  rw[hx]
  by_cases H:t<‖f x‖
  · simp[amplitudeHighSet,H,ht]
  · simp[amplitudeHighSet,H,le_of_not_gt H]

theorem lineSharpOperator_add (a r:ℝ)(f g:LineL2)(x:ℝ):
    lineSharpOperator a r (f+g) x=lineSharpOperator a r f x+lineSharpOperator a r g x:=by
  have hF:(lineSharpFrequency a r (f+g))=ᵐ[volume](lineSharpFrequency a r f+lineSharpFrequency a r g):=by
    have H:𝓕 (f+g)=(𝓕 f+𝓕 g:LineL2):=fourier_add f g
    unfold lineSharpFrequency
    rw[H]
    filter_upwards [Lp.coeFn_add (𝓕 f:LineL2) (𝓕 g:LineL2)] with y hy
    by_cases h:y∈Ioc (a-r/2) (a+r/2)
    · simp only [h,indicator_of_mem,Pi.add_apply]; change (𝓕 f+𝓕 g:LineL2) y=_;exact hy
    · simp [h]
  unfold lineSharpOperator
  rw[Real.fourierInv_congr_ae hF x]
  simp only[lineFourierInv_function,Pi.add_apply,mul_add]
  rw[integral_add]
  · apply (lineSharpFrequency_integrable a r f).mono
    · have H:Measurable (fun ξ=>linePhase ξ x):=by unfold linePhase;fun_prop
      exact H.aestronglyMeasurable.mul (lineSharpFrequency_integrable a r f).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by simp
  · apply (lineSharpFrequency_integrable a r g).mono
    · have H:Measurable (fun ξ=>linePhase ξ x):=by unfold linePhase;fun_prop
      exact H.aestronglyMeasurable.mul (lineSharpFrequency_integrable a r g).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by simp

end
end R532.CFJLZSelection
