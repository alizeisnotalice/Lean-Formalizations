module
public import R532.Gliding.ShortTimeLowerMass
public import R532.Gliding.ShortTimeWeightedNonzero

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 3000000

def shortFiniteCutoffTest (s γ M:ℝ)(hM:0<M):GlideSchwartz:=
  shortWeightedInput (-s) (-γ) (glideCutoffKernel (M/(2*Real.pi)) (div_pos hM (by positivity)))

theorem shortFiniteCutoffTest_weighted (s γ M:ℝ)(hM:0<M):
    shortWeightedInput s γ (shortFiniteCutoffTest s γ M hM)=glideCutoffKernel (M/(2*Real.pi)) (div_pos hM (by positivity)):=by
  unfold shortFiniteCutoffTest
  simpa only [neg_neg] using shortWeightedInverse (-s) (-γ) (glideCutoffKernel (M/(2*Real.pi)) (div_pos hM (by positivity)))

def shortCutoffTestL1:ℝ:=∫x,‖glideCutoffKernel 1 (by norm_num) x‖

theorem shortCutoffTestL1_pos:0<shortCutoffTestL1:=by
  have H:glideCutoffKernel 1 (by norm_num)≠0:=by
    intro h
    have HH:𝓕 (glideCutoffKernel 1 (by norm_num))=glideCutoffSchwartz 1 (by norm_num):=by unfold glideCutoffKernel;simp
    rw [h,show (𝓕 (0:GlideSchwartz):GlideSchwartz)=0 by simp] at HH
    have H0:=congrArg (fun f:GlideSchwartz=>f 0) HH
    rw [SchwartzMap.zero_apply,glideCutoffSchwartz_apply,glideCutoffFn,zero_div,glideCutoff_one (by norm_num)] at H0
    norm_num at H0
  unfold shortCutoffTestL1
  rw [←SchwartzMap.norm_toLp_one]
  exact shortSchwartz_norm_pos H

theorem shortFiniteCutoffTest_norm (s γ M:ℝ)(hM:0<M):
    eLpNorm (shortWeightedInput s γ (shortFiniteCutoffTest s γ M hM)) 1 volume=ENNReal.ofReal shortCutoffTestL1:=by
  rw [shortFiniteCutoffTest_weighted,eLpNorm_one_eq_lintegral_eNorm (glideCutoffKernel _ _).continuous.aestronglyMeasurable,
    ←ofReal_integral_norm_eq_lintegral_eNorm (glideCutoffKernel _ _).integrable,glideCutoffKernel_L1]
  rfl

theorem shortFiniteCutoffTest_observe (α s γ M t x:ℝ)(hM:0<M):
    glideObserve α t (shortFiniteCutoffTest s γ M hM) x=
      actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 t x:=by
  rw [shortObserve_endpointMultiplier α s γ t _ x,shortFiniteCutoffTest_weighted]
  let g:=glideCutoffKernel (M/(2*Real.pi)) (div_pos hM (by positivity))
  have H:𝓕 g=glideCutoffSchwartz (M/(2*Real.pi)) (div_pos hM (by positivity)):=by unfold g glideCutoffKernel;simp
  unfold actualEndpointMultiplier actualEndpointFourier actualSmoothTruncatedKernel
  change (∫ξ:ℝ,actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t x ξ*(𝓕 g) (ξ/(2*Real.pi)))/(2*(Real.pi:ℂ))=_
  rw [H]
  have hE (ξ:ℝ):glideCutoffSchwartz (M/(2*Real.pi)) (div_pos hM (by positivity)) (ξ/(2*Real.pi))=
    (glideCutoff (ξ/M):ℂ):=by
    rw [glideCutoffSchwartz_apply,glideCutoffFn,show ξ/(2*Real.pi)/(M/(2*Real.pi))=ξ/M by field_simp]
  simp_rw [hE]
  have hsupp:Function.support (fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t x ξ*(glideCutoff (ξ/M):ℂ))⊆Ioc (-(M*2)) (M*2):=by
    intro ξ hξ
    by_contra h
    have H':M*2≤ |ξ|:=by
      by_cases h':ξ≤ -(M*2)
      · rw [abs_of_nonpos (by linarith)];linarith
      · have H'':ξ>M*2:=lt_of_not_ge (fun hh=>h ⟨lt_of_not_ge h',hh⟩)
        exact (le_of_lt H'').trans (le_abs_self _)
    have hc:glideCutoff (ξ/M)=0:=glideCutoff_zero (by rw [abs_div,abs_of_pos hM];exact (le_div_iff₀ hM).mpr (by linarith))
    exact hξ (by simp [hc])
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  congr 1
  apply intervalIntegral.integral_congr
  intro ξ _
  exact mul_comm _ _

theorem shortFiniteCutoffTest_limit {α s γ t x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t| ≤1)(hx:x≠0):
    Tendsto (fun n:ℕ=>shortDifferenceObserve α t (shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)) x) atTop
      (𝓝 (actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x)):=by
  have h1:∀u:ℝ,|u| ≤1→Tendsto (fun M:ℝ=>actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 u x) atTop
      (𝓝 (actualFractionalKernel α s γ 0 0 u x)):=by
    intro u hu
    exact actual_kernel_smooth_limit hα hα1 hs hu hx γ 0 0 glideCutoff (glideCutoff_smooth.of_le (by simp)) glideCutoff_even
      (a:=1) (S:=2) (by norm_num) (by norm_num) (fun z hz=>glideCutoff_one (by rw [abs_of_nonneg hz.1];exact hz.2))
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
  refine (((h1 t ht).sub (h1 0 (by norm_num))).comp hN).congr' ?_
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply,shortDifferenceObserve]
  rw [←shortObserve_zero α (shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)) x,
    shortFiniteCutoffTest_observe,shortFiniteCutoffTest_observe]

end
end R532
