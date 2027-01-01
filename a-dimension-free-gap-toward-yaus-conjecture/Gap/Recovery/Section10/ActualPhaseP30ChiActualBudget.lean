module
public import Gap.Recovery.Section10.ActualPhaseP30ChiBudget
public import Gap.Recovery.ActualPhaseEnlargedMarker
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
set_option maxHeartbeats 1200000 in
theorem phaseChiD_fisher_le_marker {φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1){ℓ D:ℝ}
    (hD:∀y,|deriv (risingCutoff (1/3) (2/3)) y|≤D):
    recoveryBracket P.indices P.list.weight T (fun i t=>
      ∫⁻x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseChiD φ ℓ i t) x)∂weighted (I k).ρ)≤
      ENNReal.ofReal (9*D^2)*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ∂weighted (I k).ρ):=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let G i t x:=ENNReal.ofReal ⟪(I k).A x (S.G i (t,x)),S.G i (t,x)⟫_ℝ
  let A:=ENNReal.ofReal (9*D^2)
  have hG(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (G i)):=by
    let g:=S.G i
    have hg:Measurable g:=(S.fields i hi).2.1
    have hAp:Continuous (fun z:End (I k).dim×Amb (I k).dim=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
    have hAg:Measurable (fun z:ℝ×Amb (I k).dim=>(I k).A z.2 (g z)):=
      hAp.measurable.comp (((I k).pair.2.1.continuous.measurable.comp measurable_snd).prodMk hg)
    exact (hAg.inner hg).ennreal_ofReal
  have hRow(i:ℕ)(hi:i∈P.indices)(t:ℝ):
      (∫⁻x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseChiD φ ℓ i t) x)∂τ)≤
        A*∫⁻x,G i t x∂τ:=by
    have hm:Measurable (G i t):=(hG i hi).comp (measurable_const.prodMk measurable_id)
    rw [←lintegral_const_mul (μ:=τ) A hm]
    apply lintegral_mono_ae
    filter_upwards [S.phaseChiD_fisher_bound hφ hD i hi t] with x hx
    exact (ENNReal.ofReal_le_ofReal hx).trans_eq (ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg D)))
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>A*∫⁻x,G i t x∂τ) ?_).trans ?_
  · intro i hi
    exact Eventually.of_forall (hRow i hi)
  have hScale:recoveryBracket P.indices P.list.weight T (fun i t=>A*∫⁻x,G i t x∂τ)=
      A*recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,G i t x∂τ):=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hm:Measurable (fun t=>∫⁻x,G i t x∂τ):=(hG i hi).lintegral_prod_right'
    rw [lintegral_const_mul (μ:=logTime T) A hm]
    ac_rfl
  rw [hScale]
end ActualPhaseSecondMarkerData
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)
theorem phaseP18_actual_stress_budget:
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      ⟪(I k).A x (S.second.G i (t,x)),S.second.G i (t,x)⟫_ℝ∂weighted (I k).ρ)≤ENNReal.ofReal C:=by
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=S.second.formCost) ?_).trans ?_
  · intro i hi
    filter_upwards [] with t
    rw [←S.second.domain_stress_lintegral i hi t]
    unfold ActualPhaseSecondMarkerData.formCost
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _))))
  have h:=S.combinedBudget
  let a:=recoveryBracket P.indices P.list.weight T S.wJets.formCost
  let b:=recoveryBracket P.indices P.list.weight T S.second.formCost
  let d:=recoveryBracket P.indices P.list.weight T S.ψJets.formCost
  have h1:b≤a+b+d:= (le_add_of_nonneg_left (show 0≤a from zero_le)).trans (le_add_of_nonneg_right (show 0≤d from zero_le))
  exact h1.trans ((le_add_of_nonneg_right (show (0:ℝ≥0∞)≤_ from zero_le)).trans ((le_add_of_nonneg_right (show (0:ℝ≥0∞)≤_ from zero_le)).trans h))
end ActualPhaseP18Data
end YauGap.Recovery
