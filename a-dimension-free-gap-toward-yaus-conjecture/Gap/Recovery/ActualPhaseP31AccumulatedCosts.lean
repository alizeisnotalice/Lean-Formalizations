module
public import Gap.Recovery.ActualPhaseP31FisherFamily
public import Gap.Recovery.ActualPhaseP31IntegratedIntrinsicDefect
public import Gap.Recovery.ActualPhaseP31RealCostReadout
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31FisherRotationTime
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem P31_integral_ofReal_nonnegative {F:ℝ→ℝ}(hFm:Measurable F)
    (hF:∀ᵐt∂logTime T,0≤F t)(hFin:(∫⁻t,ENNReal.ofReal (F t)∂logTime T)≠⊤):
    Integrable F (logTime T)∧(∫t,F t∂logTime T)=
        (∫⁻t,ENNReal.ofReal (F t)∂logTime T).toReal:=by
  have hI:Integrable F (logTime T):=⟨hFm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hF).mpr (lt_top_iff_ne_top.mpr hFin)⟩
  exact ⟨hI,integral_eq_lintegral_of_nonneg_ae hF hFm.aestronglyMeasurable⟩

set_option maxHeartbeats 2300000 in
theorem actual_P31_accumulated_costs
    (W:ActualP31CommonJet B f)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){D:ℝ}(hD:0≤D)(hDeriv:∀x,|deriv f x|≤D)
    (hUpper:∀ᵐx∂round n,X.weight x≤2):
    let Nb:=actualP31CommonFisher (fun _ : ℕ=>X) (i:=0) W
    let Db:=∫⁻t,∫⁻x,ENNReal.ofReal (chargeDefectDensity ρ (W.val t) A x)∂round n∂logTime T
    let w:=actualP31IntegratedWeight W
    let dw:=actualP31IntegratedDerivative W
    Nb≠⊤∧Db≠⊤∧
    (∫t,∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ∂logTime T)=Nb.toReal∧
    (∫x,weakStressEnergyDensity A dw x∂weighted ρ)≤2*commonBandLength c C*Nb.toReal∧
    (∫x,chargeDefectDensity ρ w A x∂round n)≤commonBandLength c C*Db.toReal:=by
  intro Nb Db w dw
  have hGrad:=common_scale_gradient_budget_finite B
  have hFi:=actual_P31_common_jet_fisher_time B hf hfC hF hSupp hDeriv W
  have hFfin:Nb≠⊤:=ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hGrad.ne⟩) hFi
  have hDef:=actual_P31_common_jet_defect_time B hF hUpper W
  have hDfin:Db≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDef
  let N(t:ℝ):=∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ
  let E(t:ℝ):=∫x,weakStressEnergyDensity A (W.grad t) x∂weighted ρ
  let D₀(t:ℝ):=∫x,chargeDefectDensity ρ (W.val t) A x∂round n
  have hMe:=actual_P31_common_cost_measurable W
  have hN0:∀ᵐt∂logTime T,0≤N t:=ae_of_all _ fun _=>integral_nonneg_of_ae
    (pair.2.2.1.2.2.2.1.mono fun x hx=>div_nonneg (hx.2.2.1 _) (W.bounded _ _).1)
  have hD0:∀ᵐt∂logTime T,0≤D₀ t:=ae_of_all _ fun _=>integral_nonneg_of_ae (chargeDefectDensity_nonneg hn pair _)
  have hNe:(∫⁻t,ENNReal.ofReal (N t)∂logTime T)=Nb:=by
    apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    exact actual_P31_fisher_ofReal W hf hfC hF hSupp ht
  have hDe:(∫⁻t,ENNReal.ofReal (D₀ t)∂logTime T)=Db:=by
    apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    exact actual_P31_defect_ofReal W ht
  obtain ⟨hNI,hNr⟩:=P31_integral_ofReal_nonnegative hMe.2.2 hN0 (hNe.trans_ne hFfin)
  obtain ⟨hDI,hDr⟩:=P31_integral_ofReal_nonnegative hMe.1 hD0 (hDe.trans_ne hDfin)
  rw [hNe] at hNr
  rw [hDe] at hDr
  have hEin:∀t∈Ioc 0 T,E t≤2*N t:=by
    intro t ht
    have hEI:=weak_stress_energy_integrable pair ((W.weak t ht).2.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le)
    have hNF:=(actual_P31_common_jet_fisher B hf hfC hF hSupp W ht).1
    unfold E N
    rw [←integral_const_mul]
    apply integral_mono_ae hEI (hNF.const_mul 2)
    filter_upwards [pair.2.2.1.2.2.2.1,(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (W.zero t ht)] with x hx hz
    have hB:=W.bounded t x
    change ⟪A x (W.grad t x),W.grad t x⟫_ℝ≤2*(⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)
    rcases hB.1.eq_or_lt with h0|hp
    · simp [hz h0.symm]
    · rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hB.2 (hx.2.2.1 _)
  have hE0:∀ᵐt∂logTime T,0≤E t:=ae_of_all _ fun _=>integral_nonneg_of_ae
    (pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
  have hEm:Measurable E:=by
    let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
    exact ((((continuous_fst.clm_apply continuous_snd).measurable.comp
      ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk W.measurable_grad)).inner W.measurable_grad).stronglyMeasurable.integral_prod_right'.measurable)
  have hEI:Integrable E (logTime T):=(hNI.const_mul 2).mono' hEm.aestronglyMeasurable (by
    filter_upwards [hE0,ae_time T] with t ht hT
    rw [Real.norm_of_nonneg ht];exact hEin t hT)
  have hEn:(∫t,E t∂logTime T)≤2*Nb.toReal:=by
    rw [←hNr,←integral_const_mul]
    exact integral_mono_ae hEI (hNI.const_mul 2) ((ae_time T).mono hEin)
  have hFull:=actual_P31_integrated_intrinsic_defect W hF hD hDeriv hUpper
  have hL:=commonBandLength_nonneg B.hc B.hcc
  refine ⟨hFfin,hDfin,hNr,(hFull.1.trans (mul_le_mul_of_nonneg_left hEn hL)).trans_eq (by ring),?_⟩
  rw [←hDr]
  exact hFull.2
end YauGap.Recovery
