module
public import Gap.Recovery.Section10.ActualPhaseNonoscillatoryFisher
public import Gap.Recovery.Section10.ActualPhasePredecessorOccupancy
public import Gap.Recovery.ActualRecoveryIntrinsicGraphCosts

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
variable (S:ActualPhaseP18Data P δ C hδ)

set_option maxHeartbeats 1500000 in
/-- Uniform intrinsic derivative bracket for the true m₀=ψ+w², paid
by the actual P18 combined form bound and PSD two-term expansion. -/
theorem nonosc_intrinsic_budget:
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,
      ENNReal.ofReal ⟪(I k).A x (S.nonoscGradient i t x),S.nonoscGradient i t x⟫_ℝ∂weighted (I k).ρ)≤
      10*ENNReal.ofReal C:=by
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  let X i t:=∫⁻x,ENNReal.ofReal ⟪A x (S.ψJets.d i t x), S.ψJets.d i t x⟫_ℝ∂τ
  let Y i t:=∫⁻x,ENNReal.ofReal ⟪A x (S.wJets.d i t x), S.wJets.d i t x⟫_ℝ∂τ
  let n:=(I k).dim
  have hAm:Measurable (fun q:ℝ×Amb n=>A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hM {g:ℝ×Amb n→Amb n}(hg:Measurable g):Measurable (fun t=>∫⁻x,ENNReal.ofReal ⟪A x (g (t,x)),g (t,x)⟫_ℝ∂τ):=
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk hg)).inner hg).ennreal_ofReal.lintegral_prod_right'
  have hX(i:ℕ)(hi:i∈P.indices):Measurable (X i):=hM (S.ψJets.hdm i hi)
  have hY(i:ℕ)(hi:i∈P.indices):Measurable (Y i):=hM (S.wJets.hdm i hi)
  have hXF:recoveryBracket P.indices P.list.weight T X≤ENNReal.ofReal C:=by
    apply le_trans _ S.combinedBudget
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (F:=X) (G:=S.ψJets.formCost) ?_).trans ?_
    · intro i hi;filter_upwards [] with t
      exact le_add_of_nonneg_left bot_le
    · exact (le_add_of_nonneg_left bot_le).trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  have hYF:recoveryBracket P.indices P.list.weight T Y≤ENNReal.ofReal C:=by
    apply le_trans _ S.combinedBudget
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (F:=Y) (G:=S.wJets.formCost) ?_).trans ?_
    · intro i hi;filter_upwards [] with t
      exact le_add_of_nonneg_left bot_le
    · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>2*X i t+8*Y i t) ?_).trans ?_
  · intro i hi;filter_upwards [] with t
    have hXm:Measurable (fun x=>ENNReal.ofReal ⟪A x (S.ψJets.d i t x),S.ψJets.d i t x⟫_ℝ):=((
      (continuous_fst.clm_apply continuous_snd).measurable.comp ((I k).pair.2.1.continuous.measurable.prodMk (Measurable.of_uncurry_left (S.ψJets.hdm i hi)))).inner (Measurable.of_uncurry_left (S.ψJets.hdm i hi))).ennreal_ofReal
    have hYm:Measurable (fun x=>ENNReal.ofReal ⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ):=((
      (continuous_fst.clm_apply continuous_snd).measurable.comp ((I k).pair.2.1.continuous.measurable.prodMk (Measurable.of_uncurry_left (S.wJets.hdm i hi)))).inner (Measurable.of_uncurry_left (S.wJets.hdm i hi))).ennreal_ofReal
    unfold X Y
    rw [←lintegral_const_mul _ hXm,←lintegral_const_mul _ hYm,←lintegral_add_left (hXm.const_mul _)]
    apply lintegral_mono_ae
    filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hPSD
    let d:=S.nonoscGradient i t x
    let u:=S.ψJets.d i t x
    let v:=S.wJets.d i t x
    let w:=P.sec10w i t x
    have hB:0≤w∧w≤1:=activationWeight_le_one K (P.ctx i t x)
    have hDe:d=(1:ℝ) • u+(2*w) • v:=by
      unfold d u v w nonoscGradient
      rw [one_smul,show (2:ℝ)*P.sec10w i t x=P.sec10w i t x+P.sec10w i t x by ring,add_smul]
    have hD:=stress_energy_two_term hPSD.2.2.1 u v 1 (2*w)
    have hD':⟪A x d,d⟫_ℝ≤2* (1:ℝ)^2*⟪A x u,u⟫_ℝ+2*(2*w)^2*⟪A x v,v⟫_ℝ:=by
      rw [hDe]
      exact hD
    have hW:w^2≤1:=pow_le_one₀ hB.1 hB.2
    change ENNReal.ofReal ⟪A x d,d⟫_ℝ≤2*ENNReal.ofReal ⟪A x u,u⟫_ℝ+8*ENNReal.ofReal ⟪A x v,v⟫_ℝ
    have hh:⟪A x d,d⟫_ℝ≤2*⟪A x u,u⟫_ℝ+8*⟪A x v,v⟫_ℝ:=by
      have h:=mul_le_mul_of_nonneg_right hW (hPSD.2.2.1 v)
      nlinarith only [h,hD']
    apply (ENNReal.ofReal_le_ofReal hh).trans_eq
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (hPSD.2.2.1 _)) (mul_nonneg (by norm_num) (hPSD.2.2.1 _)),
      ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤8)]
    norm_num
    rfl
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>2*X i t) (G:=fun i t=>8*Y i t) (fun i hi=>(hX i hi).const_mul _),
      recoveryBracket_const_mul _ _ _ hX,recoveryBracket_const_mul _ _ _ hY]
    exact (add_le_add (mul_le_mul' le_rfl hXF) (mul_le_mul' le_rfl hYF)).trans_eq (by rw [←add_mul];norm_num)

end ActualPhaseP18Data
end YauGap.Recovery
