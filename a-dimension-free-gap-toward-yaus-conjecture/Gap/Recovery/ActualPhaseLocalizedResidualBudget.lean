module
public import Gap.Recovery.ActualPhaseLocalizedBudgetMeasurable
public import Gap.Recovery.ActualPhaseAnnularPair
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 3000000
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

def localizedResidualJ (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):ℝ:=
  r.s k*(∫x,‖S.wJets.d i t x‖^2∂round (I k).dim)+
    phaseStressCost (I:=I) (k:=k) S.wJets.d i t+
    phaseStressCost (I:=I) (k:=k) (S.localizedXiD φ ℓ) i t

theorem localizedResidualJ_nonneg (φ:ℝ→ℝ)(ℓ:ℝ)(i:ℕ)(t:ℝ):0≤S.localizedResidualJ φ ℓ i t:=
  add_nonneg (add_nonneg (mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _))
    (phaseStressCost_nonneg S.wJets.d i t)) (phaseStressCost_nonneg (S.localizedXiD φ ℓ) i t)

theorem localizedResidualJ_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (S.localizedResidualJ φ ℓ i):=
  (((((S.wJets.hdm i hi).norm.pow_const 2).stronglyMeasurable.integral_prod_right').measurable.const_mul (r.s k)).add
    (phaseStressCost_measurable S.wJets.d i (S.wJets.hdm i hi))).add
      (phaseStressCost_measurable (S.localizedXiD φ ℓ) i (S.localizedXiD_measurable hφ ℓ i hi))

theorem localizedResidualJ_form_row {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (S.localizedResidualJ φ ℓ i t)≤S.wJets.formCost i t+
      ENNReal.ofReal (phaseStressCost (I:=I) (k:=k) (S.localizedXiD φ ℓ) i t):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let dw:=S.wJets.d i t
  have hw:=S.wJets.hJet i hi t ht
  have hU:0≤r.s k*(∫x,‖dw x‖^2∂round n):=mul_nonneg (r.scale_pos k).le (integral_nonneg fun _=>sq_nonneg _)
  have hW:=phaseStressCost_nonneg (I:=I) (k:=k) S.wJets.d i t
  have hX:=phaseStressCost_nonneg (I:=I) (k:=k) (S.localizedXiD φ ℓ) i t
  unfold localizedResidualJ
  rw [ENNReal.ofReal_add (add_nonneg hU hW) hX,ENNReal.ofReal_add hU hW]
  apply add_le_add _ le_rfl
  unfold ActualPhaseWindowJets.formCost
  rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hw.2.1.integrable_norm_pow (p:=2) (by norm_num)|>.const_mul _)
    (Eventually.of_forall fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _)),
    phaseStressCost_ofReal (p k) S.wJets.d i t hw.2.1,add_assoc]
  exact le_add_of_nonneg_left bot_le

theorem localizedStress_form_sum {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    {g:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim}
    (hg:g∈({S.localizedXiD φ ℓ,S.localizedHD φ ℓ}:Set (ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)))
    {Q₀:ℝ≥0∞}
    (hQ:recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (g i t x),g i t x⟫_ℝ∂weighted (I k).ρ)≤Q₀):
    recoveryBracket P.indices P.list.weight T
      (fun i t=>ENNReal.ofReal (phaseStressCost (I:=I) (k:=k) g i t))≤Q₀:=by
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (g i t x),g i t x⟫_ℝ∂weighted (I k).ρ) ?_).trans hQ
  intro i hi
  filter_upwards [Comparison.ae_time T] with t ht
  apply le_of_eq
  apply phaseStressCost_ofReal (p k)
  rcases hg with he|he
  · rw [show g=S.localizedXiD φ ℓ from he]
    exact (S.localizedXi_jet hφ hℓ i hi ht).2.1
  · rw [show g=S.localizedHD φ ℓ from he]
    exact (S.localizedH_jet hφ hℓ i hi t).2.1

theorem localizedResidualJ_form_sum {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){ℓ:ℝ}(hℓ:0<ℓ)
    {Q₀:ℝ≥0∞}(hQ:recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal ⟪(I k).A x (S.localizedXiD φ ℓ i t x),S.localizedXiD φ ℓ i t x⟫_ℝ∂weighted (I k).ρ)≤Q₀):
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal (S.localizedResidualJ φ ℓ i t))≤ENNReal.ofReal C+Q₀:=by
  have hW (i:ℕ)(hi:i∈P.indices):Measurable (S.wJets.formCost i):=(S.phase_formCosts_measurable i hi).1
  have hX:=S.localizedStress_form_sum hφ hℓ (g:=S.localizedXiD φ ℓ) (by simp) hQ
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>S.wJets.formCost i t+ENNReal.ofReal (phaseStressCost (I:=I) (k:=k) (S.localizedXiD φ ℓ) i t)) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    exact S.localizedResidualJ_form_row hφ hℓ i hi ht
  · rw [recoveryBracket_add _ _ _ (F:=S.wJets.formCost) hW]
    apply add_le_add _ hX
    exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans
      ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans S.combinedBudget)))

theorem localizedErrorD_form_row (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T):
    ENNReal.ofReal (∫x,⟪(I k).A x (S.localizedErrorD i t x),S.localizedErrorD i t x⟫_ℝ∂weighted (I k).ρ)
      ≤2*(S.wJets.formCost i t+S.second.formCost i t):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let A:=(I k).A
  let dF:Amb n→Amb n:=roundH2Gradient (S.second.domain i t)
  let dw:=S.wJets.d i t
  have hw:=S.wJets.hJet i hi t ht
  have hF:=roundDomain_volumeHOne (S.second.domain i t)
  have hDw:MemLp dw 2 τ:=(hw.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hDF:MemLp dF 2 τ:=(hF.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hd:MemLp (dF-dw) 2 τ:=hDF.sub hDw
  have hIw:=weak_stress_energy_integrable (I k).pair hDw
  have hIF:=weak_stress_energy_integrable (I k).pair hDF
  have hIm:=weak_stress_energy_integrable (I k).pair hd
  have hSum:(∫x,⟪A x ((dF-dw) x),(dF-dw) x⟫_ℝ∂τ)≤
      2*(∫x,⟪A x (dw x),dw x⟫_ℝ∂τ)+2*(∫x,⟪A x (dF x),dF x⟫_ℝ∂τ):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hIw.const_mul _) (hIF.const_mul _)]
    apply integral_mono_ae hIm ((hIw.const_mul _).add (hIF.const_mul _))
    filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
    have h:=stress_energy_two_term hx.2.2.1 (dF x) (dw x) 1 (-1)
    simp only [one_smul,neg_one_smul,←sub_eq_add_neg,one_pow,neg_pow,even_two.neg_pow,mul_one] at h
    change ⟪A x (dF x-dw x),dF x-dw x⟫_ℝ≤2*⟪A x (dw x),dw x⟫_ℝ+2*⟪A x (dF x),dF x⟫_ℝ
    linarith only [h]
  have hN (v:Amb n→Amb n):0≤∫x,⟪A x (v x),v x⟫_ℝ∂τ:=integral_nonneg_of_ae
    ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
  refine (ENNReal.ofReal_le_ofReal hSum).trans ?_
  rw [←mul_add,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (hN dw) (hN dF)]
  apply mul_le_mul'
  · norm_num
  · apply add_le_add
    · rw [ofReal_integral_eq_lintegral_ofReal hIw ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)]
      exact le_add_of_nonneg_left bot_le
    · rw [show (∫x,⟪A x (dF x),dF x⟫_ℝ∂τ)=physicalJetEnergy (I k).ρ A (I k).pair.1.continuous (I k).pair.2.1.continuous (roundH2Gradient (S.second.domain i t)) by rw [physicalJetEnergy_eq_integral,weighted_integral_eq_mul (I k).pair]]
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (r.scale_pos k).le (sq_nonneg _)))
end ActualPhaseP18Data
end YauGap.Recovery
