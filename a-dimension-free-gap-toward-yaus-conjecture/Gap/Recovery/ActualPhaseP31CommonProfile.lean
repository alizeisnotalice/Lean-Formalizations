module
public import Gap.Recovery.ActualPhaseCenterRestriction
public import Gap.Recovery.ActualPhaseWindowSupport
public import Gap.Recovery.Section10.ActualM13SelectedTail

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Heat Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Chosen before the common-coefficient and subsequence selection.
This single root meets both the M18 schedule and the separate M13 band
used in P25, and is one on the entire P14 normal band. -/
def phaseP31CommonProfile := phasePlateauRoot (1/256) (1/8) 16 64

theorem phaseP31CommonProfile_requirements :
    ContDiff ℝ ∞ phaseP31CommonProfile ∧ HasCompactSupport phaseP31CommonProfile ∧
    (∀ x,|phaseP31CommonProfile x|≤1) ∧
    (∀ x∉Icc (1/256:ℝ) 64,phaseP31CommonProfile x=0) ∧
    ∃ L≥0,∀ x,|deriv phaseP31CommonProfile x|≤L := by
  have hS : ∀ x∉Icc (1/256:ℝ) 64,phaseP31CommonProfile x=0 := by
    intro x hx
    rw [mem_Icc,not_and_or,not_le,not_le] at hx
    rcases hx with hx|hx
    · unfold phaseP31CommonProfile phasePlateauRoot
      rw [risingCutoff_zero (by norm_num : (1/256:ℝ)<1/8) hx.le,zero_mul]
    · unfold phaseP31CommonProfile phasePlateauRoot
      rw [risingCutoff_one (by norm_num : (16:ℝ)<64) hx.le,sub_self,mul_zero]
  exact ⟨phasePlateauRoot_smooth ..,phasePlateauRoot_compact (by norm_num) (by norm_num),
    (fun x=>by unfold phaseP31CommonProfile; rw [abs_of_nonneg (phasePlateauRoot_between ..).1];exact (phasePlateauRoot_between ..).2),
    hS,phasePlateauRoot_deriv_bound (by norm_num) (by norm_num)⟩

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ} {L : NNReal} {Nmin : ℕ→ℕ}
  {j J k : ℕ} {K T α : ℝ} {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

/-- The P14 activation and its literal larger ψ cutoff are on the
same positive level of the source chosen by the common M18 schedule.
The equality is against exactly the retained row's physical Q. -/
theorem actual_phase_P31_source_dominates_windows (hK : 0<K)
    (hj : j∈Finset.Icc 2 J)
    (i : ℕ) (hi : i∈P.indices) (t : ℝ) (x : Amb (I k).dim) :
    let H:= (P.Q i).weight x*(commonScaleFactor (P.Q i) phaseP31CommonProfile t x)^2
    (P.phaseWeight i t x>0 → c j*(3/16:ℝ)^4≤H) ∧
    (P.phasePsi i t x>0 → c j*(3/16:ℝ)^4≤H) := by
  let H:=(P.Q i).weight x*(commonScaleFactor (P.Q i) phaseP31CommonProfile t x)^2
  have h := recovery_phase_windows_bounds hK
  have hg₁:=P.phase_window_support (recoveryWWindow K) h.1 hj
  have hg₂:=P.phase_window_support (phasePsiWindow K) h.2 hj
  have hOne (hx : x∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t) :
      (commonScaleFactor (P.Q i) phaseP31CommonProfile t x)^2=1 :=
    actualPhaseCenterBump_one (P.Q i) (r.scale_pos k) t hx
  refine ⟨?_,?_⟩
  · intro hx
    have he : 0<(recoveryWWindow K).value (P.ctx i t x):=by
      simpa only [recoveryWWindow_eq,RecoveryRetainedSelection.phaseWeight] using hx
    change _≤H
    unfold H
    rw [hOne (hg₁.1 i hi t x he).2,mul_one]
    exact hg₁.2 i hi t x he
  · intro hx
    have he : 0<(phasePsiWindow K).value (P.ctx i t x):=hx
    change _≤H
    unfold H
    rw [hOne (hg₂.1 i hi t x he).2,mul_one]
    exact hg₂.2 i hi t x he

end YauGap.Recovery
