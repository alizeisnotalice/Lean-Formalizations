module
public import Gap.Recovery.ActualPhaseP31TransportENN
public import Gap.Recovery.ActualPhaseP31OscillatingSourceSum
public import Gap.Recovery.Section10.PhaseTransportHeatSplit

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem phaseP31Oscillating_heat_transport_eq {φ:ℝ→ℝ} (i:ℕ)(t v:ℝ)(x:Amb (I k).dim) :
    fixedSpaceHeat (I k).dim v
      (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x=
      ∫y,kernel (I k).dim v x y • S.phaseP31OscillatingY φ i t y∂weighted (I k).ρ := by
  rw [phase_weighted_integral_smul (I k).pair]
  unfold fixedSpaceHeat
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change kernel (I k).dim v x y • (sphereBivectorCLM (I k).dim y)
    ((I k).ρ y • (I k).A y (S.phaseOscillatingD φ i t y)) = _
  rw [map_smul,smul_comm]
  rfl

set_option maxHeartbeats 2600000 in
theorem actual_P31_oscillating_transport_row
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T)
    {a b D d M:ℝ}(hb:b∈Ioc 0 1)(ha:0<a)(hal:a≤b*t)(ht₁:t≤1)(hD:0≤D)
    (hd:0<d)(hM:0≤M)
    (G:Lp ℝ 2 (weighted (I k).ρ))
    (hG:∀ᵐx∂weighted (I k).ρ,|G x|≤M)
    (hGW:∀ᵐx∂weighted (I k).ρ,(G x)^2≤M*(P.Q i).weight x)
    (hDual:∀Y:Amb (I k).dim→Amb (I k).dim,ContDiff ℝ ∞ Y→
      (∀x,‖x‖=Real.sqrt (I k).dim→⟪Y x,x⟫_ℝ=0)→
      (roundVectorPair (I k).dim (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)) Y)^2≤
        D*roundFieldCost (I k).dim (b*t) Y) :
    let n:=(I k).dim;let s:=r.s k
    let F:=(weightedGraphShift (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair.1.continuous
        (mul_pos hd (r.scale_pos k))).symm G
    let V x:=s⁻¹ • (∫v in a..b*t,fixedSpaceHeat n v
      (killingCurrent (weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t))) x)
    (∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient F x‖^2*‖V x‖^2)∂round n)≤
      ENNReal.ofReal (M/d)*(∫⁻x,‖s⁻¹ • (∫v in a..b*t,∫y,kernel n v x y•
        S.phaseP31OscillatingY φ i t y∂weighted (I k).ρ)‖ₑ^2∂(P.Q i).law)+
      ENNReal.ofReal (80*M^2)*(ENNReal.ofReal (s⁻¹)*ENNReal.ofReal D) :=by
  intro n s F V
  let μ:=round n
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let pair:=(I k).pair
  let X:=P.Q i
  let hs:=r.scale_pos k
  let hn:=zero_lt_two.trans_le (I k).dim_ge
  have hl:b*t≤1:=(mul_le_mul_of_nonneg_right hb.2 ht.1.le).trans (by simpa using ht₁)
  let R:=weakChargeCurrent (I k).ρ (I k).A (S.phaseOscillatingD φ i t)
  have hR:MemLp R 2 μ:=weak_current_memLp pair (p k) (S.phaseOscillating_jet hφ i hi ht).2.1
  obtain ⟨U,hU,hUE,hEnergy⟩:=actual_phase_transport_weak_energy (I k).dim_ge ha hal hl hD hR hDual
  have hInt₁:Integrable (fun x=>(b*t)⁻¹*‖U x‖^2) μ:=
    round_integrable_of_continuous ((hU.continuous.norm.pow 2).const_mul _)
  have hInt₂:Integrable (fixedSpaceGradientEnergy U) μ:=
    round_integrable_of_continuous (fixedSpaceGradientEnergy_continuous hU)
  rw [integral_add hInt₁ hInt₂] at hEnergy
  have hE:(∫x,fixedSpaceGradientEnergy U x∂μ)≤20*D:=by
    have hPos : 0≤∫x,(b*t)⁻¹*‖U x‖^2∂μ:=integral_nonneg (fun x=>mul_nonneg (inv_nonneg.mpr (mul_pos hb.1 ht.1).le) (sq_nonneg (‖U x‖)))
    linarith only [hEnergy,hPos]
  have hMlt:=actual_P31_transported_multiplier_ENN (X:=X) hs hd hM hD G hG hGW hU hE
  let U₀ x:=s⁻¹ • U x
  have hV:V=ᵐ[μ]U₀:=(round_support n).mono fun x hx=>congrArg (fun y=>s⁻¹ • y) (hUE x hx).symm
  have hAC:X.law≪μ:= (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le)
  have hX:V=ᵐ[X.law]U₀:=hAC.ae_le hV
  have hL:(∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient F x‖^2*‖V x‖^2)∂μ)=
      (∫⁻x,ENNReal.ofReal (s*‖roundH2Gradient F x‖^2*‖U₀ x‖^2)∂μ):=by
    apply lintegral_congr_ae
    filter_upwards [hV] with x hx
    rw [hx]
  have hRR:(∫⁻x,‖s⁻¹ • (∫v in a..b*t,∫y,kernel n v x y•
      S.phaseP31OscillatingY φ i t y∂τ)‖ₑ^2∂X.law)=(∫⁻x,‖U₀ x‖ₑ^2∂X.law):=by
    apply lintegral_congr_ae
    filter_upwards [hX] with x hx
    have he:V x=s⁻¹ • (∫v in a..b*t,∫ y,kernel n v x y • S.phaseP31OscillatingY φ i t y∂τ):=by
      unfold V
      congr 1
      apply intervalIntegral.integral_congr
      intro v hv
      exact S.phaseP31Oscillating_heat_transport_eq i t v x
    rw [←he,hx]
  change _≤ENNReal.ofReal (M/d)*_+_
  rw [hL,hRR]
  exact hMlt

end ActualPhaseP18Data
end YauGap.Recovery
