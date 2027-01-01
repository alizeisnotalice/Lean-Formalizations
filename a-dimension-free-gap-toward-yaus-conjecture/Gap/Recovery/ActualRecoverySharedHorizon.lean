module
public import Gap.Recovery.ActualRecoverySharedScheduleReceiver

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped ENNReal ContDiff NNReal Topology

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {hs : 0<s} {L : NNReal}

/-- All recovery intervals, including the wider eta derivative multiplier,
are admitted by the same earlier chosen horizon, without selecting a
second time or weight. -/
theorem recovery_shared_horizon_ranges
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (J : ℕ) (I : Finset ℕ)
    (cJ : ℕ→ℝ) (hcJ : ∀ j,0<cJ j)
    (hq : ∀ i∈I,∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (Q : ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
    (hQ : ∀ i (hi : i∈I),Q i=(O.physicalSources J i cJ hcJ (hq i hi)).pruneZero)
    {T c C : ℝ} (hc : c≤1/8) (hC : 16≤C) (hT : 0<T)
    (hTU : 2*T≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J)
    (hSmall : (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
    (hTail : (2/3:ℝ)*(T^96/(commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J)^144)≤c/2) :
    (∀ i∈I,Transport.Range (Q i) (1/256) 64 T) ∧
    (∀ i∈I,Transport.Range (Q i) (1/8) 16 T) ∧
    (∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2) := by
  have hU (i : ℕ) (hi : i∈I) : (Q i).U=commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J := by
    rw [hQ i hi]
    rfl
  have hS : 64*Real.exp 1920000*(2^52:ℝ)*T^48≤1 := by
    refine le_trans ?_ hSmall
    gcongr
    linarith only [hC]
  refine ⟨fun i hi=>⟨hs,by norm_num,by norm_num,hT,by rw [hU i hi];exact hTU,hS⟩,?_,?_⟩
  · intro i hi
    refine ⟨hs,by norm_num,by norm_num,hT,by rw [hU i hi];exact hTU,?_⟩
    refine le_trans ?_ hS
    gcongr
    norm_num
  · intro i hi
    rw [hU i hi]
    exact hTail.trans (by linarith only [hc])

end YauGap.Recovery
