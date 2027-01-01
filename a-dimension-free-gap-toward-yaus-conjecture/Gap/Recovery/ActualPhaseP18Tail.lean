module
public import Gap.Recovery.ActualPhaseEnlargedMarker
public import Gap.Recovery.ActualPhaseWindowForm

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

namespace ActualPhaseSecondMarkerData
variable {δ C : ℝ} {hδ : 0<δ} (S : ActualPhaseSecondMarkerData P δ C hδ)

def formCost (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖weightedH2Value (p k) (S.domain i t)‖^2+
    r.s k*‖roundH2Gradient (S.domain i t)‖^2+
    physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
      (roundH2Gradient (S.domain i t)))

def residualCost (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖weightedH2Value (p k) (S.domain i t)-S.W i t‖^2+(r.s k)⁻¹*
    (‖roundGraphCorrectedTensor (I k).A (I k).pair.2.1.continuous (r.s k) ((-δ) • S.domain i t)‖^2+
     ‖roundGraphNormalDefect (I k).A (I k).pair.2.1.continuous (r.s k) ((-δ) • S.domain i t)‖^2))
end ActualPhaseSecondMarkerData

/-- All three literal equation (P:18) estimates on the same actual
retained row. Explicit masses and derivative energies are measured
through their genuine weak representatives; the sum of the five
nonnegative brackets is the original combined bracket. -/
structure ActualPhaseP18Data
    (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (δ C : ℝ) (hδ : 0<δ) where
  Cm : ℝ
  Cv : ℝ
  Ce : ℝ
  Cr : ℝ
  Dm : ℝ
  Dv : ℝ
  De : ℝ
  Dr : ℝ
  wJets : ActualPhaseWindowJets P (recoveryWWindow K) Cm Cv Ce Cr
  ψJets : ActualPhaseWindowJets P (phasePsiWindow K) Dm Dv De Dr
  second : ActualPhaseSecondMarkerData P δ (Cm+Cv+Ce) hδ
  combinedBudget :
    recoveryBracket P.indices P.list.weight T wJets.formCost+
    recoveryBracket P.indices P.list.weight T second.formCost+
    recoveryBracket P.indices P.list.weight T ψJets.formCost+
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (second.enlargedValue i t x) ∂weighted (I k).ρ)+
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (weakFisherDensity (I k).A (second.enlargedValue i t)
        (second.enlargedGradient ψJets i t) x) ∂weighted (I k).ρ)≤ENNReal.ofReal C
  residual : recoveryBracket P.indices P.list.weight T second.residualCost≤ENNReal.ofReal δ*ENNReal.ofReal C

set_option maxHeartbeats 5500000 in
/-- P18 on every actual member of the earlier positive common tail, with
one constant before all its rows and all δ>0. The exact weak marker
F=Pδw, w and ψ share the same selected O,Q,cJ,T and original phase data. -/
theorem actual_phase_P18_selected_tail
    {f : ℝ→ℝ} {T₀ α₀ : ℕ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hj : 2≤j) (hK : 0<K) (hV : 0≤V) (hPg : 0≤Pgrad) (hPv : 0≤Pvol)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) :
    ∃ C≥0,∀ k (δ : ℝ) (hδ : 0<δ), Nonempty (ActualPhaseP18Data (Q.row k) δ C hδ) := by
  obtain ⟨hw,hψ⟩ := recovery_phase_windows_bounds hK
  obtain ⟨Cm,hCm,Cv,hCv,Ce,hCe,Cr,hCr,hWeight⟩ :=
    actual_phase_window_energy_uniform L j hj c hc (recoveryWWindow K) hw hV hPg hPv hL
  obtain ⟨Dm,hDm,Dv,hDv,De,hDe,Dr,hDr,hEnlarge⟩ :=
    actual_phase_window_energy_uniform L j hj c hc (phasePsiWindow K) hψ hV hPg hPv hL
  let Cw := Cm+Cv+Ce
  let Cψ := Dm+Dv+De
  have hCw : 0≤Cw := by unfold Cw; positivity
  have hCψ : 0≤Cψ := by unfold Cψ; positivity
  let C := Cw+Cw+Cψ+(Dm+Cw)+4*(Dr+Cw)
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro k δ hδ
  let P := Q.row k
  have hTU : ∀ i∈P.indices,2*T₀ (k+Q.offset)≤(P.Q i).U := fun i hi=>(Q.wide k i hi).hU
  obtain ⟨W⟩ := hWeight I r p Nmin (Q.hJ k) P (Q.hT k).1 ((Q.hT k).2.trans (by norm_num))
    hTU (Q.smallTail k) (Q.hNorm k) (Q.hM k) (Q.volume k) (Q.gradient k)
  obtain ⟨Y⟩ := hEnlarge I r p Nmin (Q.hJ k) P (Q.hT k).1 ((Q.hT k).2.trans (by norm_num))
    hTU (Q.smallTail k) (Q.hNorm k) (Q.hM k) (Q.volume k) (Q.gradient k)
  obtain ⟨S⟩ := phase_second_marker_from_window P hδ hK W hCm hCv hCe hTU
  refine ⟨⟨Cm,Cv,Ce,Cr,Dm,Dv,De,Dr,W,Y,S,?_,?_⟩⟩
  · have h := add_le_add (add_le_add (add_le_add (add_le_add (W.form_budget hCm hCv hCe)
      S.formBudget) (Y.form_budget hDm hDv hDe)) (S.enlarged_mass_budget Y hDm hCw))
        (S.enlarged_fisher_budget Y hDr hCw)
    refine h.trans_eq ?_
    change ENNReal.ofReal Cw+ENNReal.ofReal Cw+ENNReal.ofReal Cψ+ENNReal.ofReal (Dm+Cw)+
      ENNReal.ofReal (4*(Dr+Cw))=ENNReal.ofReal C
    unfold C
    rw [← ENNReal.ofReal_add hCw hCw,← ENNReal.ofReal_add (by positivity) hCψ,
      ← ENNReal.ofReal_add (by positivity) (add_nonneg hDm hCw),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · exact S.residualBudget.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by unfold C; linarith only [hCw,hCψ,hDm,hDr])))

end YauGap.Recovery
