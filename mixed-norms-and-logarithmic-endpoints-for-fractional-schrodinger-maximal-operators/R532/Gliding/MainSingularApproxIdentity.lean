module
public import R532.Gliding.MainSingularNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def mainSingularTest (M:ℝ)(hM:0<M):GlideSchwartz:=glideCutoffKernel (M/(2*Real.pi)) (div_pos hM (by positivity))

theorem mainSingularTest_norm (M:ℝ)(hM:0<M):eLpNorm (mainSingularTest M hM) 1 volume=ENNReal.ofReal shortCutoffTestL1:=by
  unfold mainSingularTest
  rw [←shortFiniteCutoffTest_weighted (s:=1) (γ:=0) M hM]
  exact shortFiniteCutoffTest_norm 1 0 M hM

theorem mainSingularTest_observe (α s γ M t x:ℝ)(hM:0<M):
    actualEndpointMultiplier α s γ 0 0 t x (mainSingularTest M hM)=actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 t x:=by
  change actualEndpointMultiplier α s γ 0 0 t x (glideCutoffKernel _ _) = _
  rw [←shortFiniteCutoffTest_weighted s γ M hM,←shortObserve_endpointMultiplier,shortFiniteCutoffTest_observe]

theorem mainSingularTest_limit {α s γ t x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t|≤1)(hx:x≠0):
    Tendsto (fun n:ℕ=>actualEndpointMultiplier α s γ 0 0 t x (mainSingularTest ((n:ℝ)+1) (by positivity))) atTop
      (𝓝 (actualFractionalKernel α s γ 0 0 t x)):=by
  have H:=actual_kernel_smooth_limit hα hα1 hs ht hx γ 0 0 glideCutoff (glideCutoff_smooth.of_le (by simp)) glideCutoff_even
    (a:=1) (S:=2) (by norm_num) (by norm_num) (fun z hz=>glideCutoff_one (by rw [abs_of_nonneg hz.1];exact hz.2))
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
  refine (H.comp hN).congr' ?_
  exact Eventually.of_forall (fun n=> (mainSingularTest_observe α s γ ((n:ℝ)+1) t x (by positivity)).symm)

/-- An actual local strong L1→Lb bound forces bounded true kernel mass on
every shell within a translated interior interval. -/
theorem mainSingular_approx_identity_receiver {α s γ b t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hb:0<b)(ht:|t|≤1)
    {U:Set ℝ}{c R:ℝ}(hBall:∀z∈Ioc (0:ℝ) R,z+c∈U)
    (C:ℝ)(hC:0<C)(H:∀f:GlideSchwartz,mainSingularStrongNorm α s γ (ENNReal.ofReal b) U f≤ENNReal.ofReal C*eLpNorm f 1 volume)
    {r R':ℝ}(hr:0<r)(hR':R'≤R):
    (∫⁻ z in Ioc r R',‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b)≤(ENNReal.ofReal C*ENNReal.ofReal shortCutoffTestL1)^b:=by
  let P:=Ioc r R'
  let Q:={x:ℝ|x-c∈P}
  have hP:MeasurableSet P:=measurableSet_Ioc
  have hQ:MeasurableSet Q:=hP.preimage (continuous_id.sub continuous_const).measurable
  have hQU:Q⊆U:=by
    intro x hx
    have hx':x-c∈P:=hx
    have H':(x-c)+c∈U:=hBall (x-c) ⟨hr.trans hx'.1,hx'.2.trans hR'⟩
    simpa using H'
  let f:=fun n:ℕ=>mainSingularTest ((n:ℝ)+1) (by positivity)
  let g:=fun n:ℕ=>(f n).compSubConstCLM ℂ c
  let V:=fun n:ℕ=>fun z:ℝ=>‖actualEndpointMultiplier α s γ 0 0 t z (f n)‖ₑ^b
  let μ:=volume.restrict P
  let D:=ENNReal.ofReal C*ENNReal.ofReal shortCutoffTestL1
  have hV:∀n,Measurable (V n):=by
    intro n
    exact ((((actualEndpoint_multiplier_continuous hα hs γ 0 0 (f n)).comp (continuous_const.prodMk continuous_id))).measurable.eNorm).pow_const _
  have hLim:∀ᵐ z∂μ,Tendsto (fun n=>V n z) atTop (𝓝 (‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) hP] with z hz
    have hZ:0<z:=hr.trans hz.1
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (continuous_eNorm.continuousAt.tendsto.comp (mainSingularTest_limit (γ:=γ) hα hα1 hs ht hZ.ne'))
  have hFat:(∫⁻ z,‖actualFractionalKernel α s γ 0 0 t z‖ₑ^b ∂μ)≤liminf (fun n=>∫⁻ z,V n z ∂μ) atTop:=by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le hV)
    apply lintegral_congr_ae
    filter_upwards [hLim] with z hz
    exact hz.liminf_eq.symm
  have hB(n:ℕ):(∫⁻ z,V n z ∂μ)≤D^b:=by
    have hPres:MeasurePreserving (fun x:ℝ=>x-c) (volume:Measure ℝ) volume:=by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-c)
    have hEq:(∫⁻ x in Q,V n (x-c))=(∫⁻ z,V n z ∂μ):=hPres.setLIntegral_comp_preimage hP (hV n)
    rw [←hEq]
    have hM:∀x,V n (x-c)≤(actualEndpointMaximal α s γ 0 0 (g n) x)^b:=by
      intro x
      apply ENNReal.rpow_le_rpow _ hb.le
      unfold g
      rw [←actualMixedInput_translate_evolution,←ofReal_norm]
      exact actualEndpoint_maximal_norm_le hα hs ht γ 0 0 x _
    refine (lintegral_mono hM).trans ?_
    refine (lintegral_mono' (Measure.restrict_mono hQU le_rfl) le_rfl).trans ?_
    have HB:=H (g n)
    rw [mainSingularStrongNorm_finite hα hs γ hb,actualMixedInput_translate_norm,mainSingularTest_norm] at HB
    have HH:=ENNReal.rpow_le_rpow HB hb.le
    rw [←ENNReal.rpow_mul,one_div_mul_cancel hb.ne',ENNReal.rpow_one] at HH
    exact HH
  refine hFat.trans ?_
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  exact iSup_le (fun n=>iInf_le_of_le n (iInf_le_of_le le_rfl (hB n)))

theorem mainSingular_strict_output {α b γ:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    {U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)
    (H:mainSingularStrongBound α (shortRatesEndpointCritical α b) γ 1 (ENNReal.ofReal b) U):
    1<b*γ:=by
  let s:=shortRatesEndpointCritical α b
  obtain ⟨hs,hs1,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hWeak:=mainSingularWeak_of_strong_finite hα hs (zero_lt_one.trans_le hb) H
  have hγ:0≤γ:=actualMixed_necessary_critical_log hα hα1 le_rfl hU hne (by rw [mainSingularCritical_eq_output hα hb];exact hWeak)
  by_contra! hβ
  obtain ⟨c,hc⟩:=hne
  obtain ⟨R,hR,hBall⟩:=Metric.isOpen_iff.mp hU c hc
  let R₁:=R/2
  have hR₁:0<R₁:=by positivity
  have hU₁:∀z∈Ioc (0:ℝ) R₁,z+c∈U:=by
    intro z hz
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_right,abs_of_pos hz.1]
    exact hz.2.trans_lt (by unfold R₁;linarith)
  obtain ⟨t,ht,R',hR'0,hR',hMass⟩:=mainSingular_kernel_shell_large hα hα1 hs hs1 hγ (zero_lt_one.trans_le hb) hβ hκ hR₁
  obtain ⟨C,hC,hB⟩:=H
  let M:ℝ:=(C*shortCutoffTestL1)^b+1
  have hM:0<M:=by unfold M;positivity [shortCutoffTestL1_pos]
  obtain ⟨r,hr,hr',hLower⟩:=hMass M hM
  have hUpper:=mainSingular_approx_identity_receiver hα hα1 hs (zero_lt_one.trans_le hb) ht hU₁ C hC hB hr hR'
  have hE:=hLower.trans hUpper
  rw [←ENNReal.ofReal_mul hC.le,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le shortCutoffTestL1_pos.le) (zero_le_one.trans hb)] at hE
  have H':M≤(C*shortCutoffTestL1)^b:=(ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg hC.le shortCutoffTestL1_pos.le) _)).mp hE
  unfold M at H'
  linarith

end
end R532
