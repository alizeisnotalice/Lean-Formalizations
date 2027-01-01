module
public import Gap.Recovery.Section10.ActualPhaseP32Base
public import Gap.Recovery.ActualDyadicExteriorCosts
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

namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)

theorem volume_budget (S:ActualPhaseP18Data P δ C hδ) (hh:0≤h)
    {D:ℝ}(hD:0≤D)
    (hb:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
      (r.s k*‖roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)‖^2))≤ENNReal.ofReal D):
    let ν:=dyadicLogTime P.indices T
    MemLp (Y.base S) 2 ((round (I k).dim).prod ν) ∧
      r.s k*(∫ z,‖Y.base S z‖^2∂(round (I k).dim).prod ν)≤D:=by
  intro ν
  let μ:=round (I k).dim
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let U i t:=∫⁻x,ENNReal.ofReal (s*‖Y.grad i (t,x)‖^2)∂μ
  have hUm (i:ℕ):Measurable (U i):=
    (((Y.grad_measurable i).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal.lintegral_prod_right'
  have hEq (i:ℕ) (t:ℝ)(ht:0<t):U i t=ENNReal.ofReal
      (s*‖roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)‖^2):=by
    let F:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
    change U i t=ENNReal.ofReal (s*‖F‖^2)
    rw [hilbert_Lp_normSq,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp F).integrable_norm_pow (p:=2) (by norm_num)).const_mul _)
      (Eventually.of_forall fun _=>mul_nonneg hs.le (sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [Y.grad_ae i t (mul_nonneg hh ht.le)] with x hx
    rw [hx]
  have hBU:recoveryBracket P.indices P.list.weight T U≤ENNReal.ofReal D:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal
      (s*‖roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)‖^2)) ?_).trans hb
    intro i hi
    filter_upwards [logTime_ae_pos T] with t ht
    exact (hEq i t ht).le
  have hWeight (i:ℕ):P.list.weight i=ENNReal.ofReal ((amplitudeLevel i)^2):=by
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  have hMeas:=(((Y.base_measurable S).norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hB:(∫⁻z,ENNReal.ofReal (s*‖Y.base S z‖^2)∂μ.prod ν)≤ENNReal.ofReal D:=by
    rw [lintegral_prod_symm _ hMeas.aemeasurable]
    have h:=dyadic_integral_dom_recoveryBracket P.indices T P.list.weight (C:=1) U hUm hBU
      (fun t=>∫⁻x,ENNReal.ofReal (s*‖Y.base S (x,t)‖^2)∂μ) ?_
    · simpa using h
    · intro i hi t ht
      rw [one_mul,hWeight,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      dsimp only
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      unfold base
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,abs_mul,sq_abs]
      have hχ₀:=risingCutoff_nonneg (1/3) (2/3) (phaseProductValue S (x,i,t))
      have hχ₁:=risingCutoff_le_one (1/3) (2/3) (phaseProductValue S (x,i,t))
      have hχsq:(risingCutoff (1/3) (2/3) (phaseProductValue S (x,i,t)))^2≤1:=by nlinarith
      calc
        _ = (risingCutoff (1/3) (2/3) (phaseProductValue S (x,i,t)))^2*
          (amplitudeLevel i^2*(s*‖Y.grad i (t,x)‖^2)) := by ring
        _ ≤ _ :=mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (mul_nonneg hs.le (sq_nonneg _))) hχsq
  have hNon:=ae_of_all (μ.prod ν) (fun z=>mul_nonneg hs.le (sq_nonneg ‖Y.base S z‖))
  have hI:Integrable (fun z=>s*‖Y.base S z‖^2) (μ.prod ν):=
    ⟨((Y.base_measurable S).norm.pow_const (2:ℕ)).aestronglyMeasurable.const_mul s,
      (hasFiniteIntegral_iff_ofReal hNon).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI':Integrable (fun z=>‖Y.base S z‖^2) (μ.prod ν):=by
    have he:=hI.const_mul s⁻¹
    simpa only [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] using he
  refine ⟨(memLp_two_iff_integrable_sq_norm (Y.base_measurable S).aestronglyMeasurable).mpr hI',?_⟩
  rw [←integral_const_mul]
  exact (ENNReal.ofReal_le_ofReal_iff hD).mp ((ofReal_integral_eq_lintegral_ofReal hI hNon).trans_le hB)
end ActualPhaseP32BaseData
end YauGap.Recovery
