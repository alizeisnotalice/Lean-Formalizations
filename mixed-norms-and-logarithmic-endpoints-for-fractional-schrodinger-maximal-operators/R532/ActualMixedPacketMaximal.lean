module
public import R532.ActualMixedMovingTaylor

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixedPacket_time_continuous {α:ℝ}(hα:0<α)(s γ κ τ x N:ℝ){h:ℝ}(hh:0<h):
    Continuous (fun t=>actualEndpointMultiplier α s γ κ τ t x (actualMixedPacket N hh)):=by
  let a:=fun z:ℝ=>actualMixedWeight s γ κ τ (N+z/h)
  let F:=fun t z:ℝ=>(a z:ℂ)*Complex.exp (((x*(N+z/h)+t*|N+z/h|^α:ℝ):ℂ)*Complex.I)*actualMixedProfile z
  let G:=fun t=>∫z:ℝ,F t z
  have ha:Continuous a:=(actualMixedWeight_continuous _ _ _ _).comp (continuous_const.add (continuous_id.div_const _))
  have hF(t:ℝ):Continuous (F t):=by
    unfold F
    have hφ:Continuous (fun z:ℝ=>x*(N+z/h)+t*|N+z/h|^α):=
      (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).add
        (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
          (continuous_const.add (continuous_id.div_const _)).abs))
    exact ((Complex.continuous_ofReal.comp ha).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hφ).mul continuous_const))).mul actualMixedProfile.continuous
  let B:=fun z:ℝ=>|a z| *‖actualMixedProfile z‖
  have hB:Continuous B:=ha.abs.mul actualMixedProfile.continuous.norm
  have hBs:HasCompactSupport B:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
    intro z hz
    by_contra! h
    have hZ:1≤|z|:=by by_contra! h';exact h (abs_le.mp h'.le)
    apply hz
    simp [B,actualMixedProfile_support z hZ]
  have hBi:Integrable B:=hB.integrable_of_hasCompactSupport hBs
  have hG:Continuous G:=by
    apply continuous_of_dominated (bound:=B)
    · intro t;exact (hF t).aestronglyMeasurable
    · intro t
      apply ae_of_all
      intro z
      unfold F B
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
    · exact hBi
    · apply ae_of_all
      intro z
      unfold F
      have hφ:Continuous (fun t:ℝ=>x*(N+z/h)+t*|N+z/h|^α):=continuous_const.add (continuous_id.mul continuous_const)
      exact (continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const))).mul continuous_const
  have he:(fun t=>actualEndpointMultiplier α s γ κ τ t x (actualMixedPacket N hh))=
      (fun t=>G t/(2*(Real.pi:ℂ))) := by
    funext t
    exact actualMixedPacket_evolution α s γ κ τ t x N hh
  rw [he]
  exact hG.div_const _

theorem actualMixedPacket_maximal_lower {α t:ℝ}(hα:0<α)(ht:|t|≤1)(s γ κ τ x N:ℝ){h:ℝ}(hh:0<h):
    ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t x (actualMixedPacket N hh)‖≤
      actualEndpointMaximal α s γ κ τ (actualMixedPacket N hh) x:=by
  let L:=actualEndpointMaximal α s γ κ τ (actualMixedPacket N hh) x
  let g:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime t) x (actualMixedPacket N hh)‖
  have hTime:Continuous actualEndpointTime:=continuous_const.max (continuous_const.min continuous_id)
  have hg:Continuous g:=ENNReal.continuous_ofReal.comp
    (((actualMixedPacket_time_continuous hα s γ κ τ x N hh).comp hTime).norm)
  have H:∀t:ℝ,g t≤L:=by
    intro t
    refine Rat.denseRange_cast.induction_on t (isClosed_le hg continuous_const) ?_
    intro q
    exact le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (q:ℝ)) x (actualMixedPacket N hh)‖) q
  have h:=H t
  unfold g L at h
  rwa [actualEndpointTime_eq ht] at h

theorem actualMixedInput_translate_fourier (f:SchwartzMap ℝ ℂ)(c ξ:ℝ):
    actualEndpointFourier (f.compSubConstCLM ℂ c) ξ=
      Complex.exp (((-c*ξ:ℝ):ℂ)*Complex.I)*actualEndpointFourier f ξ:=by
  rw [actualEndpointFourier_integral,actualEndpointFourier_integral,←integral_const_mul]
  let G:=fun y:ℝ=>Complex.exp (((-y*ξ:ℝ):ℂ)*Complex.I)*f (y-c)
  change (∫y,G y)=_
  rw [←integral_add_right_eq_self G c]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    unfold G
    dsimp only
    rw [add_sub_cancel_right,show -(y+c)*ξ= -c*ξ+(-y*ξ) by ring,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring)

theorem actualMixedInput_translate_evolution (α s γ κ τ t c x:ℝ)(f:SchwartzMap ℝ ℂ):
    actualEndpointMultiplier α s γ κ τ t x (f.compSubConstCLM ℂ c)=
      actualEndpointMultiplier α s γ κ τ t (x-c) f:=by
  unfold actualEndpointMultiplier
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    rw [actualMixedInput_translate_fourier,←mul_assoc,actualEndpoint_phase_shift]

theorem actualMixedInput_translate_maximal (α s γ κ τ c x:ℝ)(f:SchwartzMap ℝ ℂ):
    actualEndpointMaximal α s γ κ τ (f.compSubConstCLM ℂ c) x=
      actualEndpointMaximal α s γ κ τ f (x-c):=by
  unfold actualEndpointMaximal
  simp_rw [actualMixedInput_translate_evolution]

theorem actualMixedInput_translate_norm (f:SchwartzMap ℝ ℂ)(c:ℝ)(p:ℝ≥0∞):
    eLpNorm (f.compSubConstCLM ℂ c) p volume=eLpNorm f p volume:=by
  have H:=eLpNorm_comp_measurePreserving (p:=p) f.continuous.aestronglyMeasurable
    (measurePreserving_add_right (volume:Measure ℝ) (-c))
  have E:((f.compSubConstCLM ℂ c):ℝ→ℂ)=((f:ℝ→ℂ) ∘ fun x=>x+(-c)):=by
    funext x
    rw [SchwartzMap.compSubConstCLM_apply,Function.comp_def,sub_eq_add_neg]
  rw [E]
  exact H

end
end R532
