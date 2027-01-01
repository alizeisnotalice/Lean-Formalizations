module
public import Gap.Recovery.Section10.ActualPhaseResidualEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

/-- Residual energy is finite uniformly over the entire actual log-time
retained bracket, paid by P18's exact combined form cost. -/
theorem residualJ_form_sum:
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal (S.residualJ i t))≤
      3*ENNReal.ofReal C:=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let n:=(I k).dim
  have hA:Measurable (fun q:ℝ×Amb n=>(I k).A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hW (i:ℕ)(hi:i∈P.indices):Measurable (S.wJets.formCost i):=by
    unfold ActualPhaseWindowJets.formCost
    exact (((((recoveryWWindow K).value_smooth.continuous.measurable.comp (P.ctx_measurable i)).pow_const 2).ennreal_ofReal.lintegral_prod_right').add
      ((((S.wJets.hdm i hi).norm.pow_const (2:ℕ)).const_mul (r.s k)).ennreal_ofReal.lintegral_prod_right')).add
      (((continuous_fst.clm_apply continuous_snd).measurable.comp
        (hA.prodMk (S.wJets.hdm i hi))).inner (S.wJets.hdm i hi)).ennreal_ofReal.lintegral_prod_right'
  have hF (i:ℕ)(hi:i∈P.indices):Measurable (S.second.formCost i):=by
    let F t:=∫⁻x,ENNReal.ofReal ((S.second.F i (t,x))^2)∂τ
    let G t:=∫⁻x,ENNReal.ofReal (r.s k*‖S.second.G i (t,x)‖^2)∂round n
    let H t:=∫⁻x,ENNReal.ofReal ⟪(I k).A x (S.second.G i (t,x)),S.second.G i (t,x)⟫_ℝ∂τ
    have hFm:Measurable F:=(((S.second.fields i hi).1.pow_const 2).ennreal_ofReal).lintegral_prod_right'
    have hGm:Measurable G:=((((S.second.fields i hi).2.1.norm.pow_const 2).const_mul (r.s k)).ennreal_ofReal).lintegral_prod_right'
    have hHm:Measurable H:=(((continuous_fst.clm_apply continuous_snd).measurable.comp
      (hA.prodMk (S.second.fields i hi).2.1)).inner (S.second.fields i hi).2.1).ennreal_ofReal.lintegral_prod_right'
    have he:S.second.formCost i=fun t=>F t+G t+H t:=by
      funext t
      unfold ActualPhaseSecondMarkerData.formCost
      let U:=S.second.domain i t
      have hG':ENNReal.ofReal (r.s k*‖roundH2Gradient U‖^2)=G t:=by
        rw [hilbert_Lp_normSq,←integral_const_mul]
        rw [ofReal_integral_eq_lintegral_ofReal (((Lp.memLp (roundH2Gradient U)).integrable_norm_pow (p:=2) (by norm_num)).const_mul _)
          (Eventually.of_forall fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
        apply lintegral_congr_ae
        filter_upwards [((S.second.fields i hi).2.2.2.2.2.2.2 t).2.1] with x hx
        rw [show roundH2Gradient U x=S.second.G i (t,x) from hx]
      rw [ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _))) (S.second.domain_stress_nonneg i hi t),
        ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _)),
        S.second.domain_mass_eq i hi t,hG',S.second.domain_stress_lintegral i hi t]
    rw [he]
    exact (hFm.add hGm).add hHm
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>3*S.wJets.formCost i t+2*S.second.formCost i t) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    exact S.residualJ_form_row i hi ht
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>3*S.wJets.formCost i t) (fun i hi=>(hW i hi).const_mul _),
      recoveryBracket_const_mul _ _ _ hW,recoveryBracket_const_mul _ _ _ hF]
    have hB:recoveryBracket P.indices P.list.weight T S.wJets.formCost+
      recoveryBracket P.indices P.list.weight T S.second.formCost≤ENNReal.ofReal C:=
      (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
        ((le_add_of_nonneg_right bot_le).trans S.combinedBudget))
    exact ((add_le_add le_rfl (mul_le_mul' (by norm_num: (2:ℝ≥0∞)≤3) le_rfl)).trans_eq (by rw [←mul_add])).trans
      (mul_le_mul' le_rfl hB)

end ActualPhaseP18Data
end YauGap.Recovery
