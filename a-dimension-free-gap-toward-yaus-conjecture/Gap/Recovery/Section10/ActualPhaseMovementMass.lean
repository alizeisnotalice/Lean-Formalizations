module

public import Gap.Recovery.Section10.ActualPhaseMarkerMovement
public import Gap.Recovery.ActualPhaseP18Tail

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP18Data
variable (D:ActualPhaseP18Data P δ C hδ)
include D

/-- Uniform mass of the actual un-squared activation u τ in the last
P32 movement argument, from the true P18 w mass, not an unsupported
replacement by the smaller u² law. -/
theorem sec10MarkerStartingMass :
    recoveryBracket P.indices P.list.weight T
      (fun i t=>(P.sec10MarkerStartingLaw i t) univ)≤9*ENNReal.ofReal C:=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let F i t:=∫⁻ x,ENNReal.ofReal ((activationWeight K (P.ctx i t x))^2)∂τ
  have hm(i:ℕ)(_hi:i∈P.indices):Measurable (F i):=
    (((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i)).pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hW : recoveryBracket P.indices P.list.weight T F≤ENNReal.ofReal C:=by
    have hCombined:recoveryBracket P.indices P.list.weight T D.wJets.formCost≤ENNReal.ofReal C:=
      ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))).trans D.combinedBudget
    apply (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans hCombined
    intro i hi
    filter_upwards [] with t
    unfold ActualPhaseWindowJets.formCost
    change F i t≤_
    have he:F i t=∫⁻x,ENNReal.ofReal (((recoveryWWindow K).value (P.ctx i t x))^2)∂τ:=by
      simp only [F,recoveryWWindow_eq]
    rw [he]
    exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>9*F i t) ?_).trans ?_
  · intro i hi
    filter_upwards [] with t
    have hM:Measurable fun x=>ENNReal.ofReal ((activationWeight K (P.ctx i t x))^2):=
      ((activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i))).pow_const 2 |>.ennreal_ofReal
    unfold RecoveryRetainedSelection.sec10MarkerStartingLaw
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change _≤9*∫⁻x,ENNReal.ofReal ((activationWeight K (P.ctx i t x))^2)∂τ
    rw [←lintegral_const_mul _ hM]
    apply lintegral_mono
    intro x
    let w:=activationWeight K (P.ctx i t x)
    let u:=activatedFactor K (P.ctx i t x)
    change ENNReal.ofReal u≤9*ENNReal.ofReal (w^2)
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hw:w≤1/3
    · change risingCutoff (1/3) (2/3) w≤_
      rw [risingCutoff_zero (by norm_num) hw]
      positivity
    · have hp:w>1/3:=lt_of_not_ge hw
      have hW2:1≤9*w^2:=by nlinarith only [hp, sq_nonneg (w-1/3)]
      exact (risingCutoff_le_one _ _ _).trans hW2
  · rw [recoveryBracket_const_mul _ _ _ hm]
    exact mul_le_mul' le_rfl hW

end ActualPhaseP18Data

end YauGap.Recovery
