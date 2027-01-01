module
public import Gap.Recovery.ActualPhaseWindowEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit RecoveryGradientList
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  {P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {w : RecoveryWindow} {Cm Cv Ce Cr : ℝ}

namespace ActualPhaseWindowJets
variable (S : ActualPhaseWindowJets P w Cm Cv Ce Cr)

def formCost (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ x,ENNReal.ofReal ((w.value (P.ctx i t x))^2) ∂weighted (I k).ρ)+
  (∫⁻ x,ENNReal.ofReal (r.s k*‖S.d i t x‖^2) ∂round (I k).dim)+
  ∫⁻ x,ENNReal.ofReal ⟪(I k).A x (S.d i t x),S.d i t x⟫_ℝ ∂weighted (I k).ρ

set_option maxHeartbeats 2600000 in
theorem form_budget (hCm : 0≤Cm) (hCv : 0≤Cv) (hCe : 0≤Ce) :
    recoveryBracket P.indices P.list.weight T S.formCost≤ENNReal.ofReal (Cm+Cv+Ce) := by
  let τ := weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let M (i : ℕ) (t : ℝ) := ∫⁻ x,ENNReal.ofReal ((w.value (P.ctx i t x))^2) ∂τ
  let V (i : ℕ) (t : ℝ) := ∫⁻ x,ENNReal.ofReal (r.s k*‖S.d i t x‖^2) ∂round (I k).dim
  let E (i : ℕ) (t : ℝ) := ∫⁻ x,ENNReal.ofReal ⟪(I k).A x (S.d i t x),S.d i t x⟫_ℝ ∂τ
  have hM (i : ℕ) (_hi : i∈P.indices) : Measurable (M i) :=
    (((w.value_smooth.continuous.measurable.comp (P.ctx_measurable i)).pow_const 2).ennreal_ofReal).lintegral_prod_right'
  have hV (i : ℕ) (hi : i∈P.indices) : Measurable (V i) :=
    (((S.hdm i hi).norm.pow_const (2:ℕ)).const_mul (r.s k)).ennreal_ofReal.lintegral_prod_right'
  have hMass : recoveryBracket P.indices P.list.weight T M≤ENNReal.ofReal Cm := by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>∫⁻ x,ENNReal.ofReal (w.value (P.ctx i t x)) ∂τ) ?_).trans S.mass
    intro i hi
    filter_upwards [] with t
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have h := w.value_between (P.ctx i t x)
    nlinarith only [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  change recoveryBracket P.indices P.list.weight T (fun i t=>M i t+V i t+E i t)≤_
  rw [recoveryBracket_add _ _ _ (F:=fun i t=>M i t+V i t) (G:=E) (fun i hi=>(hM i hi).add (hV i hi)),recoveryBracket_add _ _ _ (F:=M) (G:=V) hM,
    ENNReal.ofReal_add (add_nonneg hCm hCv) hCe,ENNReal.ofReal_add hCm hCv]
  exact add_le_add (add_le_add hMass S.volume) S.energy

end ActualPhaseWindowJets
end YauGap.Recovery
