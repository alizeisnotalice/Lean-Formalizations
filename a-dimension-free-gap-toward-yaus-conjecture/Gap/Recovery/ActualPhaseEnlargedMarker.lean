module
public import Gap.Recovery.ActualPhaseSecondMarkerGraph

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

theorem marker_mass_budget :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ((S.F i (t,x))^2) ∂weighted (I k).ρ)≤ENNReal.ofReal C := by
  refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans S.formBudget
  intro i hi
  filter_upwards [] with t
  rw [← S.domain_mass_eq i hi t]
  exact ENNReal.ofReal_le_ofReal (by
    change ‖weightedH2Value (p k) (S.domain i t)‖^2≤‖weightedH2Value (p k) (S.domain i t)‖^2+
      r.s k*‖roundH2Gradient (S.domain i t)‖^2+
      physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
        (roundH2Gradient (S.domain i t))
    linarith only [mul_nonneg (r.scale_pos k).le (sq_nonneg ‖roundH2Gradient (S.domain i t)‖),S.domain_stress_nonneg i hi t])

theorem marker_stress_budget :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal ⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ ∂weighted (I k).ρ)≤ENNReal.ofReal C := by
  refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans S.formBudget
  intro i hi
  filter_upwards [] with t
  rw [← S.domain_stress_lintegral i hi t]
  exact ENNReal.ofReal_le_ofReal (by
    change physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
      (roundH2Gradient (S.domain i t))≤‖weightedH2Value (p k) (S.domain i t)‖^2+
      r.s k*‖roundH2Gradient (S.domain i t)‖^2+
      physicalJetEnergy (I k).ρ (I k).A (I k).pair.1.continuous (I k).pair.2.1.continuous
        (roundH2Gradient (S.domain i t))
    linarith only [sq_nonneg ‖weightedH2Value (p k) (S.domain i t)‖,mul_nonneg (r.scale_pos k).le (sq_nonneg ‖roundH2Gradient (S.domain i t)‖)])

theorem enlarged_mass_budget {Cm Cv Ce Cr : ℝ}
    (Jψ : ActualPhaseWindowJets P (phasePsiWindow K) Cm Cv Ce Cr) (hCm : 0≤Cm) (hC : 0≤C) :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (S.enlargedValue i t x) ∂weighted (I k).ρ)≤ENNReal.ofReal (Cm+C) := by
  let τ := weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  have hψm (i : ℕ) : Measurable (Function.uncurry (P.phasePsi i)) :=
    (activationEnlargement_smooth K).continuous.measurable.comp (P.ctx_measurable i)
  have hSlice (i : ℕ) (t : ℝ) : Measurable (P.phasePsi i t) :=
    Measurable.of_uncurry_left (hψm i)
  have hLocalMass (i : ℕ) (t : ℝ) :
      (∫⁻ x,ENNReal.ofReal (S.enlargedValue i t x) ∂τ)=
        (∫⁻ x,ENNReal.ofReal (P.phasePsi i t x) ∂τ)+∫⁻ x,ENNReal.ofReal ((S.F i (t,x))^2) ∂τ := by
    calc
      _ = ∫⁻ x,ENNReal.ofReal (P.phasePsi i t x)+ENNReal.ofReal ((S.F i (t,x))^2) ∂τ := by
        apply lintegral_congr
        intro x
        change ENNReal.ofReal (activationEnlargement K (P.ctx i t x)+(S.F i (t,x))^2)=_
        exact ENNReal.ofReal_add (activationEnlargement_between K _).1 (sq_nonneg _)
      _ = _ := lintegral_add_left ((hSlice i t).ennreal_ofReal) _
  let X i t := ∫⁻ x,ENNReal.ofReal (P.phasePsi i t x) ∂τ
  let Y i t := ∫⁻ x,ENNReal.ofReal ((S.F i (t,x))^2) ∂τ
  have hEq : (fun i t=>∫⁻ x,ENNReal.ofReal (S.enlargedValue i t x) ∂τ)=(fun i t=>X i t+Y i t) :=
    funext fun i=>funext fun t=>hLocalMass i t
  change recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻ x,ENNReal.ofReal (S.enlargedValue i t x) ∂τ)≤_
  rw [hEq,recoveryBracket_add _ _ _ (F:=X) (G:=Y)
      (fun i _=>((hψm i).ennreal_ofReal).lintegral_prod_right'),ENNReal.ofReal_add hCm hC]
  have hX : recoveryBracket P.indices P.list.weight T X≤ENNReal.ofReal Cm := by
    change recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻ x,ENNReal.ofReal (activationEnlargement K (P.ctx i t x)) ∂τ)≤_
    simpa only [phasePsiWindow_eq] using Jψ.mass
  exact add_le_add hX S.marker_mass_budget

set_option maxHeartbeats 5000000 in
/-- The exact original P18 Fisher budget on the actual same retained phase
enlargement V=ψ+F². There is no assumed regularity or lower bound on V
around its zero set. The true weak first jet comes from the two actual
squared factors. -/
theorem enlarged_fisher_budget {Cm Cv Ce Cr : ℝ}
    (Jψ : ActualPhaseWindowJets P (phasePsiWindow K) Cm Cv Ce Cr) (hCr : 0≤Cr) (hC : 0≤C) :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻ x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.enlargedGradient Jψ i t) x)
      ∂weighted (I k).ρ)≤ENNReal.ofReal (4*(Cr+C)) := by
  let τ := weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let A := (I k).A
  let pair := (I k).pair
  let U₁ i t := ∫⁻ x,ENNReal.ofReal ⟪A x (Jψ.droot i t x),Jψ.droot i t x⟫_ℝ ∂τ
  let U₂ i t := ∫⁻ x,ENNReal.ofReal ⟪A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ ∂τ
  have hA : Measurable (fun v : ℝ×Amb (I k).dim=>A v.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hU (d : ℝ×Amb (I k).dim→Amb (I k).dim) (hd : Measurable d) :
      Measurable (fun t=>∫⁻ x,ENNReal.ofReal ⟪A x (d (t,x)),d (t,x)⟫_ℝ ∂τ) := by
    have hApp : Measurable (fun v : ℝ×Amb (I k).dim=>A v.2 (d v)) :=
      (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hd)
    have hF : Measurable (Function.uncurry (fun t x=>ENNReal.ofReal ⟪A x (d (t,x)),d (t,x)⟫_ℝ)) :=
      (hApp.inner hd).ennreal_ofReal
    exact hF.lintegral_prod_right'
  have hU₁m (i : ℕ) (hi : i∈P.indices) : Measurable (U₁ i) :=
    hU (Function.uncurry (Jψ.droot i)) (Jψ.hdrm i hi)
  have hU₂m (i : ℕ) (hi : i∈P.indices) : Measurable (U₂ i) := hU (S.G i) (S.fields i hi).2.1
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (F:=fun i t=>∫⁻ x,ENNReal.ofReal
      (weakFisherDensity A (S.enlargedValue i t) (S.enlargedGradient Jψ i t) x) ∂τ)
    (G:=fun i t=>ENNReal.ofReal 4*(U₁ i t+U₂ i t)) ?_).trans ?_
  · intro i hi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) T)))] with t ht
    have h := (S.enlarged_weak_fisher_slice Jψ i hi t ht).2.2
    rw [S.domain_stress_lintegral i hi t] at h
    exact h
  · rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>U₁ i t+U₂ i t) (fun i hi=>(hU₁m i hi).add (hU₂m i hi)),
      recoveryBracket_add _ _ _ (F:=U₁) (G:=U₂) hU₁m,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_add hCr hC]
    exact mul_le_mul' le_rfl (add_le_add Jψ.rootEnergy S.marker_stress_budget)

end ActualPhaseSecondMarkerData
end YauGap.Recovery
