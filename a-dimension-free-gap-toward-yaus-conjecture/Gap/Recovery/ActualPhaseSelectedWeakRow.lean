module
public import Gap.Recovery.ActualPhaseSelectedProjectionRow
public import Gap.Recovery.ActualPhaseBorelSupportTransport
public import Gap.Recovery.ActualPhaseCenterAreaReceiver
public import Gap.Recovery.ActualPhaseP25Coefficients
public import Gap.Recovery.ActualPhaseProjectedRow
public import Gap.Recovery.ActualPhaseProjectionSupport
public import Gap.Recovery.ActualPhaseProjectionScalarReadout
public import Gap.Recovery.ActualPhaseSmoothingCost
public import Gap.Recovery.ActualPhaseCenterMassBound
public import Gap.Recovery.ActualPhaseP25Trace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

theorem actual_phase_selected_projection_row_bound
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hK : 0<K) (hj : j∈Finset.Icc 2 J)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (hWrep : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    (hLaw : ∀ i,raw ((I k).ρ*W i)=(P.Q i).law)
    {i : ℕ} (hi : i∈P.indices)
    (hWide : Transport.Range (P.Q i) (1/256) 64 T)
    (hNormal : Transport.Range (P.Q i) (1/8) 16 T)
    {t ε η δ C : ℝ} (ht : t∈Ioc 0 T) (ht₁ : t≤1) (hε : ε∈Ioc 0 1)
    (hη : 0<η) {hδ : 0<δ} (S : ActualPhaseP18Data P δ C hδ)
    {a M H : ℝ} (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hRes : ∀ᵐ x ∂round (I k).dim,positiveHeatPrimitive (I k).dim t
      (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k) x≤ENNReal.ofReal (H*δ))
    (N : PhaseNormalSampling (I k).A)
    {m : Amb (I k).dim→ℝ} (hm : AEStronglyMeasurable m (round (I k).dim))
    (hmB : ∀ᵐ x ∂round (I k).dim,|m x|≤M)
    (hmS : ∀ᵐ x ∂round (I k).dim,P.phaseWeight i t x≤a→m x=0) :
    let d := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N m d)^2≤
      5*(phaseP25SmallCoefficient c j a M H ε η δ*r.s k*phaseOriginalSupportEnergy P a i t+
         phaseP25BadCoefficient c j M ε*r.s k*
          (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6 i t).toReal+
          phaseP25FirstCoefficient ε*(roundTangentDualNorm (I k).dim t
            (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m x)) • (I k).A x (gradS (r.a k) x)))^2)
 := by
  intro d
  let n := (I k).dim
  let G := actualPhaseRestrictedWeight (P.Q i) (W i) t
  let w := P.phaseWeight i t
  let b := c j*(3/16:ℝ)^4
  have hG : Charge G := (hW i).mul ((actualPhaseCenterBump_mask (P.Q i) hWide).mask t ht).charge
  have hGm : Measurable G := hG.meas
  have hwm : Measurable w := (activationWeight_smooth K).continuous.measurable.comp
    ((P.ctx_measurable i).comp (measurable_const.prodMk measurable_id))
  have hLower : ∀ᵐ x ∂round n,a<w x→b≤G x :=
    actual_phase_restricted_weight_lower_round (P:=P) hK hj hWrep i hi t ha
  let D₂ (v : Amb n→ℝ) := phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N v d)^2
  let X (v : Amb n→ℝ) x := ((amplitudeLevel i)⁻¹*((I k).ρ x*v x)) • (I k).A x (gradS (r.a k) x)
  let C₀ := phaseP25SmallCoefficient c j a M H ε η δ*r.s k*phaseOriginalSupportEnergy P a i t
  let C₁ := phaseP25BadCoefficient c j M ε*r.s k*
    (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6 i t).toReal
  let C₂ := phaseP25FirstCoefficient ε
  let V (v : Amb n→ℝ) := 5*(C₀+C₁+C₂*(roundTangentDualNorm n t (X v))^2)
  change D₂ m≤V m
  refine @phase_borel_support_transport (Amb n) _ (round n) m w G a M b hm hwm hGm hM hmB hmS hLower D₂ V ?_ ?_ ?_
  · intro u hu
    have hUa : phaseProjectedCharge (I k).ρ N u d=ᵐ[round n] phaseProjectedCharge (I k).ρ N m d :=
      hu.mono fun x hx=>congrArg (fun z:ℝ=>((I k).ρ x*z) • phasePhysicalProjectedField N d x) hx
    exact congrArg (fun z:ℝ=>z^2) (phase_projected_dual_congr_ae t hUa)
  · intro u hu
    have hXa : X u=ᵐ[round n] X m := hu.mono fun x hx=>
      congrArg (fun z:ℝ=>((amplitudeLevel i)⁻¹*((I k).ρ x*z)) • (I k).A x (gradS (r.a k) x)) hx
    exact congrArg (fun z:ℝ=>5*(C₀+C₁+C₂*z^2)) (phase_first_dual_congr_ae t hXa)
  · intro u hu huB huS
    exact actual_phase_selected_projection_borel_row_bound P hK hj hW hWrep hLaw hi hWide hNormal
      ht ht₁ hε hη S ha hM hH hRes N hu huB huS

end YauGap.Recovery
