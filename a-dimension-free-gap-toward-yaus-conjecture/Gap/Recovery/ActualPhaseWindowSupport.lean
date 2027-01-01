module
public import Gap.Recovery.ActualPhaseRootIntrinsicAssembly
public import Gap.Recovery.ActualRecoverySelectedTail
public import Gap.Recovery.ActualRecoveryM26PhysicalBounds

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- The two literal Section 10 square cutoffs and their smooth roots
fit the same actual retained normal band and original dyadic support. -/
def RecoveryWindow.PhaseBounds (w : RecoveryWindow) : Prop :=
  w.Valid ∧ (1/4:ℝ)≤w.a₀ ∧ w.a₃≤6 ∧ (1/4:ℝ)≤w.b₀ ∧ (1/8:ℝ)≤w.t₀ ∧ w.t₃≤16

theorem recovery_phase_windows_bounds {K : ℝ} (hK : 0<K) :
    (recoveryWWindow K).PhaseBounds ∧ (phasePsiWindow K).PhaseBounds := by
  exact ⟨⟨recoveryWWindow_valid hK,by norm_num [recoveryWWindow],by norm_num [recoveryWWindow],
    by norm_num [recoveryWWindow],by norm_num [recoveryWWindow],by norm_num [recoveryWWindow]⟩,
    ⟨phasePsiWindow_valid hK,by norm_num [phasePsiWindow],by norm_num [phasePsiWindow],
    by norm_num [phasePsiWindow],by norm_num [phasePsiWindow],by norm_num [phasePsiWindow]⟩⟩

theorem RecoveryWindow.phase_support {w : RecoveryWindow} (hw : w.PhaseBounds) (z : Fin 5→ℝ)
    (hz : w.value z≠0) : z 0∈Icc (1/4:ℝ) 6 ∧ z 4∈Icc (1/8:ℝ) 16 ∧ (1/4:ℝ)<z 2 := by
  have h := w.value_support hw.1 hz
  exact ⟨⟨hw.2.1.trans h.1.1.le,h.1.2.le.trans hw.2.2.1⟩,
    ⟨hw.2.2.2.2.1.trans h.2.2.2.2.1.le,h.2.2.2.2.2.le.trans hw.2.2.2.2.2⟩,
    hw.2.2.2.1.trans_lt h.2.2.1⟩

theorem RecoveryWindow.phase_root_support {w : RecoveryWindow} (hw : w.PhaseBounds) (z : Fin 5→ℝ)
    (hz : w.rootValue z≠0) : z 0∈Icc (1/4:ℝ) 6 ∧ z 4∈Icc (1/8:ℝ) 16 ∧ (1/4:ℝ)<z 2 := by
  exact w.phase_support hw z (by rw [← w.rootValue_sq]; exact pow_ne_zero 2 hz)

namespace RecoveryRetainedSelection
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

def phaseWeight (i : ℕ) (t : ℝ) (x : Amb (I k).dim) := activationWeight K (P.ctx i t x)
def phasePsi (i : ℕ) (t : ℝ) (x : Amb (I k).dim) := activationEnlargement K (P.ctx i t x)
def phasePsiRoot (i : ℕ) (t : ℝ) (x : Amb (I k).dim) := (phasePsiWindow K).rootValue (P.ctx i t x)

theorem phasePsiRoot_sq (i : ℕ) (t : ℝ) (x : Amb (I k).dim) : P.phasePsiRoot i t x^2=P.phasePsi i t x :=
  (phasePsiWindow K).rootValue_sq _

theorem phase_window_support (w : RecoveryWindow) (hw : w.PhaseBounds)
    (hj : j∈Finset.Icc 2 J) :
    (∀ i∈P.indices,∀ t x,0<w.value (P.ctx i t x)→
      r.a k x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t) ∧
    (∀ i∈P.indices,∀ t x,0<w.value (P.ctx i t x)→c j*(3/16:ℝ)^4≤(P.Q i).weight x) := by
  refine ⟨?_,?_⟩
  · intro i hi t x hx
    have h := w.phase_support hw (P.ctx i t x) hx.ne'
    have h₀ : r.a k x/amplitudeLevel i∈Icc (1/4:ℝ) 6 := h.1
    have h₄ : (P.Q i).scale t x/r.s k∈Icc (1/8:ℝ) 16 := h.2.1
    exact ⟨h₀,⟨(le_div_iff₀ (r.scale_pos k)).mp h₄.1,(div_le_iff₀ (r.scale_pos k)).mp h₄.2⟩⟩
  · intro i hi t x hx
    have h := w.phase_support hw (P.ctx i t x) hx.ne'
    let M := weightedH2Value (p k) (recoverySelectedMajorant I r p k)
    let Q := (P.O.physicalSources J i c hc (P.hq i hi)).pruneZero
    have hcpt := P.O.retained_positive_component hj (P.hN i hi) M K (P.hPos i hi) c hc (P.hq i hi)
    have hEq : P.Q i=Q := P.hQ i hi
    let z := (j,i,true)
    have hU : (1/4:ℝ)<weightedH2Value (p k) (Q.component z).u x := by
      rw [← hcpt.2.2.2 t x]
      change (1/4:ℝ)<P.O.retainedContext j i M Q t x 2
      rw [← hEq]
      exact h.2.2
    have hB : (Q.component z).b<1/16 := hcpt.2.1
    rw [hEq]
    exact Q.weight_ge_component hcpt.1 x (by norm_num : (0:ℝ)≤3/16) (by linarith only [hU,hB])

theorem phase_window_root_support (w : RecoveryWindow) (hw : w.PhaseBounds)
    (hj : j∈Finset.Icc 2 J) :
    (∀ i∈P.indices,∀ t x,0<w.rootValue (P.ctx i t x)→
      r.a k x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t) ∧
    (∀ i∈P.indices,∀ t x,0<w.rootValue (P.ctx i t x)→c j*(3/16:ℝ)^4≤(P.Q i).weight x) := by
  have h := P.phase_window_support w hw hj
  have hp (i : ℕ) (t : ℝ) (x : Amb (I k).dim) (h₀ : 0<w.rootValue (P.ctx i t x)) :
      0<w.value (P.ctx i t x) := by
    rw [← w.rootValue_sq]
    exact sq_pos_of_pos h₀
  exact ⟨fun i hi t x hx=>h.1 i hi t x (hp i t x hx),fun i hi t x hx=>h.2 i hi t x (hp i t x hx)⟩

end RecoveryRetainedSelection
end YauGap.Recovery
