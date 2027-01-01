module
public import Gap.Recovery.ActualPhaseP31IntegratedWeak
public import Gap.Recovery.ActualPhaseP31FiniteProduct
public import Gap.Recovery.ActualPhaseP31RealCostReadout

public import Gap.Recovery.ActualPhaseP31IntegratedIntrinsicDefect
public import Gap.Recovery.ActualM22IntegratedWeakCap

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_M22_integrated_intrinsic_defect_cap (W:ActualP31CommonJet B f)
    (hF:∀x,|f x|≤1){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    {P:ℝ}(hP:0≤P)(hUpper:∀ᵐx∂round n,X.weight x≤P):
    let N:=commonBandLength c C
    let w:=actualP31IntegratedWeight W
    let dw:=actualP31IntegratedDerivative W
    (∫x,weakStressEnergyDensity A dw x∂weighted ρ)≤N*
      (∫t,∫x,weakStressEnergyDensity A (W.grad t) x∂weighted ρ∂logTime T)∧
    (∫x,chargeDefectDensity ρ w A x∂round n)≤N*
        (∫t,∫x,chargeDefectDensity ρ (W.val t) A x∂round n∂logTime T):=by
  intro N w dw
  let μ:=round n
  let τ:=weighted ρ
  let ν:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨hFLp,hGLp⟩:=actual_M22_common_jet_prod_memLp_cap W hF hD hDeriv hP hUpper
  have hWeak:=(actual_M22_integrated_weak_source_cap W hF hD hDeriv hP hUpper).1
  let S: Set (Amb n×ℝ):={z|z.1∈centralBand c C s X.scale z.2}
  have hS:MeasurableSet S:=by
    have hV₀:Measurable (Function.uncurry X.scale):=X.scale_joint_measurable B.hs.le
    have hV:Measurable (fun z:Amb n×ℝ=>X.scale z.2 z.1):=by
      change Measurable (Function.uncurry X.scale ∘ Prod.swap)
      exact hV₀.comp measurable_swap
    change MeasurableSet {z:Amb n×ℝ|c*s≤X.scale z.2 z.1∧X.scale z.2 z.1≤C*s}
    exact (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hO:∀ᵐx∂μ,ν {t|(x,t)∈S}≤ENNReal.ofReal N:=
    (round_support n).mono fun x hx=>actual_P31_band_log_mass B hx
  have hSupp:∀ᵐz∂μ.prod ν,z∉S→W.val z.2 z.1=0∧W.grad z.2 z.1=0:=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_time T)] with z ht
    exact W.support z.2 ht z.1
  have hN:0≤N:=commonBandLength_nonneg B.hc B.hcc
  have hAC:τ≪μ:=withDensity_absolutelyContinuous _ _
  have hACp:τ.prod ν≪μ.prod ν:=hAC.prod Measure.AbsolutelyContinuous.rfl
  have hGLpτ:MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 (τ.prod ν):=by
    apply (hGLp.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [←Measure.prod_smul_left]
    exact Measure.prod_mono p.weighted_le le_rfl
  let E(z:Amb n×ℝ):=⟪A z.1 (W.grad z.2 z.1),W.grad z.2 z.1⟫_ℝ
  have hEm:AEStronglyMeasurable E (τ.prod ν):=
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((pair.2.1.continuous.measurable.comp measurable_fst).aestronglyMeasurable.prodMk hGLpτ.aestronglyMeasurable)).inner hGLpτ.aestronglyMeasurable
  have hEi:Integrable E (τ.prod ν):=by
    refine (hGLpτ.integrable_norm_pow (p:=2) (by norm_num)).mono' hEm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1] with z hz
    change ‖E z‖≤‖W.grad z.2 z.1‖^2
    rw [Real.norm_of_nonneg (hz.2.2.1 _)]
    exact hz.2.2.2.1 _
  have hI:=overlap_stress_integral ν pair hGLp S hS hN hO (hSupp.mono fun z hz he=>(hz he).2) hWeak.2.1
  have hR:(∫x,weakStressEnergyDensity A dw x∂τ) =Mixed.intrinsic ρ A (hWeak.2.1.toLp _):=by
    unfold Mixed.intrinsic weakStressEnergyDensity
    apply integral_congr_ae
    filter_upwards [hAC.ae_le hWeak.2.1.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨?_,?_⟩
  · rw [hR]
    refine hI.trans_eq ?_
    rw [integral_prod_symm E hEi]
    rfl
  · let wfac (x:Amb n):ℝ:=ρ x*Real.sqrt (1-hsSq (complement A x))
    have hm:Continuous wfac:=pair.1.continuous.mul (Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_hsSq (n:=n)).comp (continuous_complement pair.2.1.continuous))))
    obtain ⟨M,hM⟩:=norm_ae_bounded_round (round_support n) hm.continuousOn
    let V(z:Amb n×ℝ):=wfac z.1*W.val z.2 z.1
    have hV:MemLp V 2 (μ.prod ν):=by
      apply (hFLp.norm.const_smul M).mono'
        (((hm.measurable.comp measurable_fst).mul (W.measurable_val.comp measurable_swap)).aestronglyMeasurable)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM] with z hz
      change ‖wfac z.1*W.val z.2 z.1‖≤M*‖W.val z.2 z.1‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    have hVSupp:∀ᵐz∂μ.prod ν,z∉S→V z=0:=hSupp.mono fun z hz he=>by simp [V,(hz he).1]
    have hOverlap:= (overlap_integral_memLp μ ν V hV S hS hN hO hVSupp).2
    have hEq(x:Amb n)(hx:‖x‖=Real.sqrt n)(v:ℝ):
        ‖wfac x*v‖^2=chargeDefectDensity ρ (fun _=>v) A x:=by
      have hB:0≤1-hsSq (complement A x):=sub_nonneg.mpr (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1)
      rw [Real.norm_eq_abs,sq_abs]
      unfold wfac chargeDefectDensity
      rw [mul_pow,mul_pow,Real.sq_sqrt hB]
      ring
    have hLeft:(∫x,‖∫t,V (x,t)∂ν‖^2∂μ)=∫x,chargeDefectDensity ρ w A x∂μ:=by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      change ‖∫t,wfac x*W.val t x∂ν‖^2=_
      rw [integral_const_mul]
      exact hEq x hx (w x)
    have hVi:=hV.integrable_norm_pow (p:=2) (by norm_num)
    rw [hLeft,integral_prod_symm _ hVi] at hOverlap
    refine hOverlap.trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    exact hEq x hx (W.val t x)

end YauGap.Recovery
