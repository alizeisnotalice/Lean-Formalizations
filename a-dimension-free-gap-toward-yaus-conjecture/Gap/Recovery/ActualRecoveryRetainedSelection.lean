module
public import Gap.Recovery.ActualRecoverySelectedRow
public import Gap.Recovery.ActualRecoverySharedHorizon
public import Gap.Recovery.ActualRecoveryDetectorReady
public import Gap.Recovery.ActualRecoverySelectedBounds
public import Gap.Recovery.ActualRecoveryM27RealVanishing
public import Gap.Recovery.ActualRecoveryM26RealError
public import Gap.Selection.PotentialPairing

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

variable (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
  (p : ∀ k,RoundDensityBounds (I k).ρ)

def recoverySelectedMajorant (k : ℕ) :=
  actualAmplitudeMajorant (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair (r.scale_pos k)
    (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩)
    (smoothGraphMap (I k).dim ⟨r.b k,(r.smooth k).2.2.1⟩)
    (smoothGraphMap (I k).dim ⟨r.c₂ k,(r.smooth k).2.2.2⟩)

/-- Keep the true selected obstacle family, exact pruned sources and all its
retained rows. The phase and recovery proofs may consume the same data. -/
structure RecoveryRetainedSelection (L : NNReal) (Nmin : ℕ→ℕ)
    (j J k : ℕ) (K T α : ℝ) (c : ℕ→ℝ) (hc : ∀ j,0<c j) where
  O : CommonOrderObstacleFamily (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair
      (r.scale_pos k) (r.smooth k).2.1 L
  hCoeff : ∀ j∈Finset.Icc 2 J,O.hasCoefficientBudget (Nmin k) j
  indices : Finset ℕ
  hNmin : ∀ i∈indices,i<Nmin k
  hN : ∀ i∈indices,i<O.N j
  hLow : ∀ i∈indices,r.s k*(amplitudeLevel i)^2≤α
  hq : ∀ i∈indices,∃ z∈commonOrderIndices J i O.N,weightedH2Value (p k) (O.source z).q≠0
  Q : ℕ→CommonPhysicalSources (zero_lt_two.trans_le (I k).dim_ge) (p k) (I k).pair
      (r.s k) (ℕ×(ℕ×Bool))
  hQ : ∀ i (hi : i∈indices),Q i=(O.physicalSources J i c hc (hq i hi)).pruneZero
  hPos : ∀ i∈indices,0<weighted (I k).ρ (O.retainedMarker j i (weightedH2Value (p k)
      (recoverySelectedMajorant I r p k)) K)
  hMass :
    let ctx i := O.retainedContext j i (weightedH2Value (p k) (recoverySelectedMajorant I r p k)) (Q i)
    let m := commonActivatedMass (I k).ρ indices T K ctx
    let w := c j*(1/4:ℝ)^4
    let H := (3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
    ENNReal.ofReal (Real.log 2/96)*(1/32:ℝ≥0∞)≤
      m+ENNReal.ofReal (Real.log 2/96)*ENNReal.ofReal (6*α/(T*w)) ∧ m≤12*H

namespace RecoveryRetainedSelection

variable {I r p} {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
    {c : ℕ→ℝ} {hc : ∀ j,0<c j}
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

def ctx (i : ℕ) := P.O.retainedContext j i (weightedH2Value (p k) (recoverySelectedMajorant I r p k)) (P.Q i)

theorem ctx_measurable (i : ℕ) : Measurable (Function.uncurry (P.ctx i)) :=
  P.O.retainedContext_measurable j i _ (P.Q i)

def list : RecoveryGradientList (I k).dim ℕ :=
  actualRecoveryList (I k).pair (r.scale_pos k) (r.a k) (r.b k) (r.smooth k).2.1 (r.smooth k).2.2.1
    (fun x hx=>potential_charge_of_chain (I k).pair (fun y hy=>(r.chain k y hy).2.1) hx)
    P.indices T K P.ctx P.ctx_measurable

theorem list_mass : P.list.mass=commonActivatedMass (I k).ρ P.indices T K P.ctx :=
  actualRecoveryList_mass _ _ _ _ _ _ _ _ _ _ _ _

theorem list_bounds (hSmall : 6*α/(T*(c j*(1/4:ℝ)^4))≤1/64) :
    ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞)≤P.list.mass ∧
    P.list.mass≤12*((3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)) := by
  rw [P.list_mass]
  obtain ⟨h₁,h₂⟩ := P.hMass
  refine ⟨?_,h₂⟩
  let m := commonActivatedMass (I k).ρ P.indices T K P.ctx
  let q := ENNReal.ofReal (Real.log 2/96)
  have hq : q≠⊤ := ENNReal.ofReal_ne_top
  have h64 : ENNReal.ofReal (1/64:ℝ)=1/64 := by norm_num [ENNReal.ofReal_div_of_pos]
  have h32 : ENNReal.ofReal (1/32:ℝ)=1/32 := by norm_num [ENNReal.ofReal_div_of_pos]
  have hle : q*(1/32:ℝ≥0∞)≤m+q*(1/64:ℝ≥0∞) := by
    refine h₁.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
    exact (ENNReal.ofReal_le_ofReal hSmall).trans_eq h64
  have hh : q*(1/64:ℝ≥0∞)+q*(1/64:ℝ≥0∞)≤m+q*(1/64:ℝ≥0∞) := by
    rw [← mul_add,← h64,← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1/64:ℝ)+1/64=1/32 by norm_num,h32,h64]
    exact hle
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hq (by norm_num))).mp hh

end RecoveryRetainedSelection

set_option maxHeartbeats 2200000 in
theorem choose_recovery_retained_selection
    (Nmin : ℕ→ℕ) (L : NNReal) {j J k : ℕ} (hj : 2≤j) (hjJ : j≤J)
    {K T α : ℝ} (hK : 0<K) (hT : 0<T) (hTs : T≤1/4) (hα : 0≤α)
    (hBase : HasCommonBaseRow I r p L (zero_lt_two.trans_le hj) K k)
    (hOrd : ∀ j∈Finset.Icc 2 J,HasCoefficientOrder I r p Nmin L j k)
    (hTop : ∀ᵐ x ∂weighted (I k).ρ,|r.a k x|<amplitudeLevel (Nmin k))
    (R₀ : Finset ℕ) (hR₀ : ∀ i∈R₀,r.s k*(amplitudeLevel i)^2≤α)
    (hRmass : (1/16:ℝ≥0∞)≤∑ i∈R₀,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hTU : 2*T≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    Nonempty (RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) := by
  obtain ⟨O,hO,R,hSub,hNmin,hN,hLow,hq,Q,hQ,hPos,hMass⟩ :=
    selected_recovery_physical_row I r p Nmin L hj hjJ hK hT hTs hα hBase hOrd hTop R₀ hR₀ hRmass c hc hTU
  exact ⟨⟨O,hO,R,hNmin,hN,hLow,hq,Q,hQ,hPos,hMass⟩⟩

end YauGap.Recovery
