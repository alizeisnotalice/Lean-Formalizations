module
public import Gap.Recovery.ActualPhaseCenterRestriction
public import Gap.Recovery.ActualPhaseWindowSupport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Endpoint Moving Selection Heat Comparison Transfer
open scoped ENNReal ContDiff NNReal InnerProductSpace Topology
set_option maxHeartbeats 2000000

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}

/-- Choose the true bounded Borel common weights for every original row,
with the exact same physical source measures and AE original weights. -/
theorem actual_phase_center_common_weights
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc) :
    ∃ W : ℕ→Amb (I k).dim→ℝ,
      (∀ i,Charge (W i)) ∧ (∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight) ∧
      ∀ i,raw ((I k).ρ*W i)=(P.Q i).law := by
  have h (i : ℕ) := exists_common_density (P.Q i) (r.scale_pos k).le
  choose W hP hQ hR using h
  exact ⟨W,hP,hQ,hR⟩

/-- Uniform reciprocal support bound for the true restricted law.
The exceptional set of points is independent of the moving time. -/
theorem actual_phase_restricted_weight_lower
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hK : 0<K) (hj : j∈Finset.Icc 2 J)
    {W : ℕ→Amb (I k).dim→ℝ}
    (hW : ∀ i,W i=ᵐ[weighted (I k).ρ] (P.Q i).weight)
    (i : ℕ) (hi : i∈P.indices) :
    ∀ᵐ x ∂weighted (I k).ρ, ∀ t,0<P.phaseWeight i t x→
      c j*(3/16:ℝ)^4≤actualPhaseRestrictedWeight (P.Q i) (W i) t x := by
  have hSupp := P.phase_window_support (recoveryWWindow K) (recovery_phase_windows_bounds hK).1 hj
  filter_upwards [hW i] with x hx
  intro t ht
  have ht' : 0<(recoveryWWindow K).value (P.ctx i t x) := by
    simpa only [recoveryWWindow_eq,RecoveryRetainedSelection.phaseWeight] using ht
  have hb := (hSupp.1 i hi t x ht').2
  change _≤W i x*actualPhaseCenterBump (P.Q i) t x
  rw [actualPhaseCenterBump_one (P.Q i) (r.scale_pos k) t hb,mul_one,hx]
  exact hSupp.2 i hi t x ht'

end YauGap.Recovery
