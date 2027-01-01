module
public import Gap.Recovery.ActualPhaseCenterAreaReceiver
public import Gap.Recovery.Section10.ActualM13SelectedTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison Transfer InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

def phaseP25MixedAngleCost (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (W : ℕ→Amb (I k).dim→ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∑ i∈P.indices.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
    mixedTime T (2*ε) (RoundNormal.angularI (I k).dim (zero_lt_two.trans_le (I k).dim_ge) (I k).ρ (I k).A)
      (W i.1) (W i.1) (commonScaleFactor (P.Q i.1) ((phasePlateauRoot (1/256) (1/8) 16 64)^2))

/-- Exact M13 mixed-time bracket from the strengthened common schedule
feeds the actual center area bound. The angular argument order is
swapped using the actual symmetric transported loss pairing. -/
theorem actual_phase_M13_area_receiver (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hWide : ∀ i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    {W : ℕ→Amb (I k).dim→ℝ} (hW : ∀ i,Charge (W i))
    (hLaw : ∀ i,raw ((I k).ρ*W i)=(P.Q i).law)
    {ε η Cang : ℝ} (hε : 0<ε) (hη : 0<η) (hCang : 0≤Cang)
    (hM13 : phaseP25MixedAngleCost P W ε≤ENNReal.ofReal (Cang*r.s k)) :
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
      (phaseCenterAreaCost (r.s k) (phaseSelectedCenterSet P W ε η) i t))≤ENNReal.ofReal (Cang/η^2) := by
  apply actual_phase_selected_center_area_budget P hWide hW hLaw hε hη hCang
  let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
  let G i (t : ℝ) := actualPhaseRestrictedWeight (P.Q i) (W i) t
  let F i t := ENNReal.ofReal (RoundNormal.angularI (I k).dim hn (I k).ρ (I k).A (2*(ε*t))
    ((G i t)∘radial (I k).dim) ((W i)∘radial (I k).dim))
  let F' i t := ENNReal.ofReal (RoundNormal.angularI (I k).dim hn (I k).ρ (I k).A ((2*ε)*t)
    ((W i)∘radial (I k).dim) ((G i t)∘radial (I k).dim))
  have hEq (i : ℕ) (hi : i∈P.indices) : F i=ᵐ[logTime T] F' i := by
    filter_upwards [ae_time T] with t ht
    have hG : Charge (G i t) := (hW i).mul ((actualPhaseCenterBump_mask (P.Q i) (hWide i hi)).mask t ht).charge
    unfold F F'
    rw [show (2*ε)*t=2*(ε*t) by ring,
      ← (actual_pair hn (p k) (I k).pair (2*(ε*t)) hG (hW i)).1,
      ← (actual_pair hn (p k) (I k).pair (2*(ε*t)) (hW i) hG).1]
    exact pair_comm hn (2*(ε*t)) ((rho_charge (p k) (I k).pair).mul hG)
      ((rho_charge (p k) (I k).pair).mul (hW i)) (tangent_obs hn (I k).pair)
  change recoveryBracket P.indices P.list.weight T F≤_
  refine (recoveryBracket_mono_ae _ _ _ (G:=F') fun i hi=>(hEq i hi).mono fun _ h=>h.le).trans ?_
  have hSum : recoveryBracket P.indices P.list.weight T F'=phaseP25MixedAngleCost P W ε := by
    unfold recoveryBracket phaseP25MixedAngleCost
    let f (i : ℕ) := ENNReal.ofReal (amplitudeLevel i)^2*(∫⁻ t,F' i t ∂logTime T)
    change (∑ i∈P.indices,f i)=∑ i∈P.indices.attach,f i.1
    exact (Finset.sum_attach P.indices f).symm
  rw [hSum,mul_comm (r.s k) Cang]
  exact hM13

end YauGap.Recovery
