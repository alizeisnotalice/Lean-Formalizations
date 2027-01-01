module
public import Gap.Recovery.ActualPhaseSelectedWeakRow
public import Gap.Recovery.ActualPhaseP25LimitAlgebra
public import Gap.Recovery.ActualPhaseM13Receiver
public import Gap.Recovery.ActualPhaseP25BandMeas
public import Gap.Recovery.ActualPhaseP25BracketCore

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

/-- The actual entire P25 second projection at fixed ε,η,δ admits one
true bracket estimate using the existing P23 vanishing cost and first
P25 dual norm. The original test multiplier is not time-smoothed or
reselected in δ. -/
theorem actual_phase_P25_fixed_bracket
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hK : 0<K) (hj : j∈Finset.Icc 2 J) (hT : T≤1)
    (hNorm : (graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (hWrep : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    (hLaw : ∀ i,raw ((I k).ρ*W i)=(P.Q i).law)
    (hWide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    (hNormal : ∀ i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
    {ε η δ C : ℝ} (hε : ε∈Ioc 0 1) (hη : 0<η) {hδ : 0<δ}
    (S : ActualPhaseP18Data P δ C hδ)
    {a M H : ℝ} (ha : 0<a) (hM : 0≤M) (hH : 0≤H)
    (hRes : ∀ i∈P.indices,∀ t∈Ioc 0 T,∀ᵐ x ∂round (I k).dim,
      positiveHeatPrimitive (I k).dim t
        (fun y=>(I k).ρ y*(S.second.F i (t,y)-P.phaseWeight i t y)^2/r.s k) x≤ENNReal.ofReal (H*δ))
    (N : PhaseNormalSampling (I k).A)
    (m : ℕ→ℝ→Amb (I k).dim→ℝ)
    (hm : ∀ i∈P.indices,∀ t∈Ioc 0 T,AEStronglyMeasurable (m i t) (round (I k).dim))
    (hmB : ∀ i∈P.indices,∀ t∈Ioc 0 T,∀ᵐ x ∂round (I k).dim,|m i t x|≤M)
    (hmS : ∀ i∈P.indices,∀ t∈Ioc 0 T,∀ᵐ x ∂round (I k).dim,P.phaseWeight i t x≤a→m i t x=0) :
    let d i := gradS ((amplitudeLevel i)⁻¹ • r.a k)
    let U i t := ENNReal.ofReal ((roundTangentDualNorm (I k).dim t
        (fun x=>((amplitudeLevel i)⁻¹*((I k).ρ x*m i t x)) • (I k).A x (gradS (r.a k) x)))^2)
    let F i t := ENNReal.ofReal ((phaseProjectedDualNorm t (phaseProjectedCharge (I k).ρ N (m i t) (d i)))^2)+U i t
    recoveryBracket P.indices P.list.weight T F/ENNReal.ofReal (r.s k)≤
      ENNReal.ofReal (5*phaseP25SmallCoefficient c j a M H ε η δ)*
        ENNReal.ofReal (4*(phaseExteriorOverlapBound/a))+
      ENNReal.ofReal (5*phaseP25BadCoefficient c j M ε)*
        recoveryBracket P.indices P.list.weight T
          (phaseOriginalBandCost S ε (phaseSelectedCenterSet P W ε η) (phaseP25Cutoff a) (1/4) 6)+
      (ENNReal.ofReal (5*phaseP25FirstCoefficient ε)+1)*
        (recoveryBracket P.indices P.list.weight T U/ENNReal.ofReal (r.s k)) := by
  intro d U F
  exact actual_phase_P25_bracket_from_rows P hNorm hW hε hη S ha hM hH N m
    (fun i hi t ht=>actual_phase_selected_projection_row_bound P hK hj hW hWrep hLaw hi
      (hWide i hi) (hNormal i hi) ht (ht.2.trans hT) hε hη S ha hM hH (hRes i hi t ht)
      N (hm i hi t ht) (hmB i hi t ht) (hmS i hi t ht))

end YauGap.Recovery
