module
public import R532.ActualMovingFullMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualMovingAmplitudeArg (a:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):ℝ:=
  ((g x).re^2+(g x).im^2)/a^2

theorem actualMovingAmplitudeArg_eq (a:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualMovingAmplitudeArg a g x=‖g x‖^2/a^2:=by
  unfold actualMovingAmplitudeArg
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem actualMovingAmplitudeArg_smooth (a:ℝ)(g:SchwartzMap ℝ ℂ):
    ContDiff ℝ ∞ (actualMovingAmplitudeArg a g):=
  (((Complex.reCLM.contDiff.comp (g.smooth ⊤)).pow 2).add
    ((Complex.imCLM.contDiff.comp (g.smooth ⊤)).pow 2)).div_const _

def actualMovingHighFn (a:ℝ)(g:SchwartzMap ℝ ℂ)(x:ℝ):ℂ:=
  (1-actualCrossingLowCutoff (actualMovingAmplitudeArg a g x))*g x

theorem actualMovingHighFn_smooth (a:ℝ)(g:SchwartzMap ℝ ℂ):
    ContDiff ℝ ∞ (actualMovingHighFn a g):=
  (contDiff_const.sub (actualCrossingLowCutoff_smooth.comp (actualMovingAmplitudeArg_smooth a g))).mul (g.smooth ⊤)

theorem actualMovingHighFn_zero {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ){x:ℝ}(h:‖g x‖≤a):
    actualMovingHighFn a g x=0:=by
  unfold actualMovingHighFn
  rw [actualMovingAmplitudeArg_eq,actualCrossingLowCutoff_one]
  · simp
  · rw [abs_of_nonneg (by positivity)]
    have HH:‖g x‖^2/a^2≤1:=(div_le_one (sq_pos_of_pos ha)).mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
    exact HH.trans (by norm_num)

theorem actualMovingHighFn_compact {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ):
    HasCompactSupport (actualMovingHighFn a g):=by
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  have hT:Tendsto (fun x=>‖g x‖) (cocompact ℝ) (𝓝 0):=by
    change Tendsto ((fun z:ℂ=>‖z‖) ∘ (g:ℝ→ℂ)) (cocompact ℝ) (𝓝 0)
    simpa only [norm_zero] using (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.comp g.tendsto_cocompact
  have H:∀ᶠ x in cocompact ℝ,‖g x‖<a:=hT.eventually (gt_mem_nhds ha)
  filter_upwards [H] with x hx
  exact actualMovingHighFn_zero ha g hx.le

def actualMovingHigh {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=
  (actualMovingHighFn_compact ha g).toSchwartzMap (actualMovingHighFn_smooth a g)

def actualMovingLow {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ):SchwartzMap ℝ ℂ:=g-actualMovingHigh ha g

theorem actualMovingAmplitude_add {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ):
    actualMovingHigh ha g+actualMovingLow ha g=g:=by unfold actualMovingLow;abel

theorem actualMovingAmplitude_high_bound {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    ‖actualMovingHigh ha g x‖≤‖g x‖:=by
  change ‖actualMovingHighFn a g x‖≤_
  unfold actualMovingHighFn actualCrossingLowCutoff
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr actualCrossingLowBump.le_one)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (actualCrossingLowBump.nonneg))

theorem actualMovingAmplitude_low_eq {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualMovingLow ha g x=actualCrossingLowCutoff (actualMovingAmplitudeArg a g x)*g x:=by
  change g x-actualMovingHighFn a g x=_
  unfold actualMovingHighFn
  ring

theorem actualMovingAmplitude_low_bound {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    ‖actualMovingLow ha g x‖≤‖g x‖:=by
  rw [actualMovingAmplitude_low_eq,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (actualCrossingLowCutoff_norm _)

theorem actualMovingAmplitude_low_zero {a:ℝ}(ha:0<a)(g:SchwartzMap ℝ ℂ){x:ℝ}(h:2*a<‖g x‖):
    actualMovingLow ha g x=0:=by
  rw [actualMovingAmplitude_low_eq,actualMovingAmplitudeArg_eq,actualCrossingLowCutoff_zero,zero_mul]
  rw [abs_of_nonneg (by positivity)]
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<‖g x‖+2*a by positivity)]

theorem actualMovingAmplitude_high_power {a p:ℝ}(ha:0<a)(hp:0<p)(g:SchwartzMap ℝ ℂ):
    (∫⁻x,‖actualMovingHigh ha g x‖ₑ^p)≤highPower volume g p a:=by
  unfold highPower
  apply lintegral_mono
  intro x
  by_cases h:a<‖g x‖
  · simp only [h,if_true]
    exact ENNReal.rpow_le_rpow (by rw [←ofReal_norm,←ofReal_norm];exact ENNReal.ofReal_le_ofReal (actualMovingAmplitude_high_bound ha g x)) hp.le
  · have hz:actualMovingHigh ha g x=0:=actualMovingHighFn_zero ha g (le_of_not_gt h)
    simp [h,hz,ENNReal.zero_rpow_of_pos hp]

theorem actualMovingAmplitude_low_power {a p:ℝ}(ha:0<a)(hp:0<p)(g:SchwartzMap ℝ ℂ):
    (∫⁻x,‖actualMovingLow ha g x‖ₑ^p)≤lowPower volume g p (2*a):=by
  unfold lowPower
  apply lintegral_mono
  intro x
  by_cases h:2*a<‖g x‖
  · simp [h,actualMovingAmplitude_low_zero ha g h,ENNReal.zero_rpow_of_pos hp,not_le.mpr h]
  · simp only [le_of_not_gt h,if_true]
    exact ENNReal.rpow_le_rpow (by rw [←ofReal_norm,←ofReal_norm];exact ENNReal.ofReal_le_ofReal (actualMovingAmplitude_low_bound ha g x)) hp.le

theorem actualMoving_multiplier_add {α s:ℝ}(hα:0<α)(hs:0<s)(t x:ℝ)(f g:SchwartzMap ℝ ℂ):
    actualEndpointMultiplier α s 0 0 0 t x (f+g)=
      actualEndpointMultiplier α s 0 0 0 t x f+actualEndpointMultiplier α s 0 0 0 t x g:=by
  unfold actualEndpointMultiplier
  rw [←add_div]
  congr 1
  rw [←integral_add (actualCrossingRay_integrable hα hs t x f) (actualCrossingRay_integrable hα hs t x g)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    unfold actualEndpointFourier
    rw [FourierTransform.fourier_add]
    simp only [SchwartzMap.add_apply,mul_add]

theorem actualMoving_maximal_add {α s:ℝ}(hα:0<α)(hs:0<s)(f g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualEndpointMaximal α s 0 0 0 (f+g) x≤
      actualEndpointMaximal α s 0 0 0 f x+actualEndpointMaximal α s 0 0 0 g x:=by
  unfold actualEndpointMaximal
  apply iSup_le
  intro t
  rw [actualMoving_multiplier_add hα hs]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup (fun r:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s 0 0 0 (actualEndpointTime (r:ℝ)) x f‖) t)
    (le_iSup (fun r:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s 0 0 0 (actualEndpointTime (r:ℝ)) x g‖) t)

end
end R532
