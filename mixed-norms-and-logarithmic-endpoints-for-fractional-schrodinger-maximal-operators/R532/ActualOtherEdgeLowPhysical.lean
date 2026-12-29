module
public import R532.ActualOtherEdgeHighFinal
public import R532.ActualOtherEdgeLowEnvelope
public import R532.Gliding.MainSingularWeightAlgebra
public import R532.CFJLZ36.LowpassKernel
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.OtherEdge R532.CFJLZ36
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeLowOutput (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):ℂ:=
  actualEndpointTruncatedMultiplier 1 α s 0 0 0 (T x) x g

theorem otherEdgeLow_integral (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    otherEdgeLowOutput α s T g x=∫η,(actualEndpointCutoff (2*Real.pi*η):ℂ)*otherEdgeWaveIntegrand α s T g x η:=by
  let H:=fun ξ:ℝ=>(actualEndpointCutoff ξ:ℂ)*actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 (T x) x ξ*actualEndpointFourier g ξ
  have hπ:0<2*Real.pi:=by positivity
  have hI:(∫η,H (2*Real.pi*η))=(∫ξ,H ξ)/(2*(Real.pi:ℂ)):=by
    rw [Measure.integral_comp_mul_left H (2*Real.pi),abs_of_pos (inv_pos.mpr hπ),Complex.real_smul,Complex.ofReal_inv]
    push_cast
    ring
  calc
    _=(∫ξ,H ξ)/(2*(Real.pi:ℂ)):=by
      unfold otherEdgeLowOutput actualEndpointTruncatedMultiplier
      simp only [one_mul,div_one]
      change (∫ξ in (-4:ℝ)..4,H ξ)/(2*(Real.pi:ℂ))=_
      rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun ξ=>by
        by_cases h:ξ∈Ioc (-4:ℝ) 4
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]
          have hX:3 < |ξ|:=by
            rcases le_or_gt ξ (-4) with hx|hx
            · rw [abs_of_nonpos (by linarith)];linarith
            · have hx':4<ξ:=lt_of_not_ge (fun hh=>h ⟨hx,hh⟩)
              rw [abs_of_nonneg (by linarith)];linarith
          unfold H
          rw [actualEndpointCutoff_zero _ hX,Complex.ofReal_zero,zero_mul,zero_mul]
    _=∫η,H (2*Real.pi*η):=hI.symm
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by
        unfold H actualEndpointFourier actualFractionalPhysicalRayIntegrand actualPhaseExp actualLogWeight otherEdgeWaveIntegrand
        dsimp only
        rw [show 2*Real.pi*η/(2*Real.pi)=η by field_simp [Real.pi_ne_zero] ]
        simp only [Real.rpow_zero,mul_one,div_one,one_mul]
        have he:x*(2*Real.pi*η)=2*Real.pi*η*x:=by ring
        rw [he]
        ring

theorem otherEdgeFull_integral (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    actualEndpointMultiplier α s 0 0 0 (T x) x g=∫η,otherEdgeWaveIntegrand α s T g x η:=by
  let H:=fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 (T x) x ξ*actualEndpointFourier g ξ
  have hπ:0<2*Real.pi:=by positivity
  have hI:(∫η,H (2*Real.pi*η))=(∫ξ,H ξ)/(2*(Real.pi:ℂ)):=by
    rw [Measure.integral_comp_mul_left H (2*Real.pi),abs_of_pos (inv_pos.mpr hπ),Complex.real_smul,Complex.ofReal_inv]
    push_cast;ring
  change (∫ξ,H ξ)/(2*(Real.pi:ℂ))=_
  rw [←hI]
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by
    unfold H actualEndpointFourier actualFractionalPhysicalRayIntegrand actualPhaseExp actualLogWeight otherEdgeWaveIntegrand
    dsimp only
    rw [show 2*Real.pi*η/(2*Real.pi)=η by field_simp [Real.pi_ne_zero] ]
    simp only [Real.rpow_zero,mul_one,div_one,one_mul]
    have he:x*(2*Real.pi*η)=2*Real.pi*η*x:=by ring
    rw [he]

theorem otherEdge_split {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    actualEndpointMultiplier α s 0 0 0 (T x) x g=
      otherEdgeHighOutput α s T g x+otherEdgeLowOutput α s T g x:=by
  rw [otherEdgeFull_integral,otherEdgeLow_integral]
  unfold otherEdgeHighOutput
  let F:=otherEdgeWaveIntegrand α s T g x
  have hF:=otherEdgeWaveIntegrand_integrable hs α T g x
  have hB:Integrable (fun η=>(actualEndpointCutoff (2*Real.pi*η):ℂ)*F η):=by
    apply hF.norm.mono'
      ((Complex.continuous_ofReal.measurable.comp (actualEndpointCutoff_smooth.continuous.measurable.comp (measurable_const.mul measurable_id))).mul
        (otherEdgeWaveIntegrand_measurable α s T g x)).aestronglyMeasurable
    exact ae_of_all _ fun η=>by
      change ‖(actualEndpointCutoff (2*Real.pi*η):ℂ)*F η‖≤ ‖F η‖
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (actualEndpointCutoff_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (actualEndpointCutoff_le_one _)
  have hA:Integrable (fun η=>((1-actualEndpointCutoff (2*Real.pi*η):ℝ):ℂ)*F η):=by
    convert hF.sub hB using 1
    funext η
    simp only [Pi.sub_apply,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [←integral_add hA hB]
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by dsimp only;push_cast;ring

theorem otherEdgeHighOutput_measurable {s:ℝ}(hs:0≤ s)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(g:LinePacket):
    Measurable (otherEdgeHighOutput α s T g):=by
  apply measurable_of_tendsto_metrizable (f:=fun n=>otherEdgeHighPartial α s T g n)
  · intro n;exact otherEdge_highPartial_measurable hs α T hT g n
  · exact tendsto_pi_nhds.mpr (fun x=>otherEdgeHigh_limit hs α T g x)

theorem otherEdgeLowOutput_measurable {α s:ℝ}(hα:0<α)(hs:0<s)(T:ℝ→ℝ)(hT:Measurable T)(g:LinePacket):
    Measurable (otherEdgeLowOutput α s T g):=by
  have he:otherEdgeLowOutput α s T g=fun x=>actualEndpointMultiplier α s 0 0 0 (T x) x g-otherEdgeHighOutput α s T g x:=by
    funext x
    rw [otherEdge_split hs.le α T g x]
    abel
  rw [he]
  exact ((actualEndpoint_multiplier_continuous hα hs 0 0 0 g).measurable.comp (hT.prodMk measurable_id)).sub
    (otherEdgeHighOutput_measurable hs.le α T hT g)

theorem otherEdge_low_strong_power {α s p:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hp:1<p):
    ∃K:ℝ≥0∞,K≠⊤∧∀T:ℝ→ℝ,Measurable T→(∀x,|T x|≤1)→∀g:LinePacket,
      (∫⁻x,‖otherEdgeLowOutput α s T g x‖ₑ^(2*p))≤ K*(∫⁻y,‖g y‖ₑ^p)^2:=by
  obtain ⟨E,hE,hEI,hEn,hB⟩:=lowpassKernel_envelope hα hα1 hs
  obtain ⟨M,hM,hM'⟩:=lowpassKernel_trivial hs α
  let E':=fun x=>min (E x) M
  have hE':Measurable E':=hE.min measurable_const
  have hEn':∀x,0≤ E' x:=fun x=>le_min (hEn x) hM.le
  have hEI':Integrable E':=hEI.mono' hE'.aestronglyMeasurable (ae_of_all _ fun x=>by
    rw [Real.norm_of_nonneg (hEn' x)]
    exact min_le_left _ _)
  obtain ⟨C,hC,H⟩:=otherEdge_bounded_envelope_double hp E' hE' hEI' hEn' M hM.le (fun x=>min_le_right _ _)
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  intro T hT hTB g
  apply H (fun y=>‖g y‖ₑ) g.continuous.measurable.eNorm (otherEdgeLowOutput α s T g)
    (otherEdgeLowOutput_measurable hα hs T hT g)
  intro x
  unfold otherEdgeLowOutput
  rw [actualEndpoint_truncated_convolution hα (by norm_num:0<(1:ℝ)) s 0 0 0 (T x) x g]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  apply lintegral_mono
  intro y
  change ‖lowpassKernel α s (T x) (x-y)*g y‖ₑ≤ ENNReal.ofReal (E' (x-y))*‖g y‖ₑ
  rw [eNorm_mul,←ofReal_norm]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_min (hB (T x) (hTB x) _) (hM' (T x) _))) (by positivity)

end
end R532
