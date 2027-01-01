module
public import Gap.Recovery.Section10.ActualPhaseP32BaseVolume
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


theorem stress_budget (S:ActualPhaseP18Data P δ C hδ) (hh:0≤h)
    {D:ℝ}(hD:0≤D)
    (hb:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (S.second.enlargedValue i t x*⟪(I k).A x (roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x),
        roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t) x⟫_ℝ)∂weighted (I k).ρ)≤ENNReal.ofReal D):
    let ν:=dyadicLogTime P.indices T
    (∫ z,⟪(I k).A z.1 (Y.base S z),Y.base S z⟫_ℝ∂(weighted (I k).ρ).prod ν)≤9*D:=by
  intro ν
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let A:=(I k).A
  let n:=(I k).dim
  let U i t:=if i∈P.indices then ∫⁻x,ENNReal.ofReal
    (S.second.enlargedValue i t x*⟪A x (Y.grad i (t,x)),Y.grad i (t,x)⟫_ℝ)∂τ else 0
  have hAm:Measurable (fun z:ℝ×Amb n=>A z.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hUm (i:ℕ):Measurable (U i):=by
    by_cases hi:i∈P.indices
    · unfold U
      simp only [if_pos hi]
      exact ((S.second.enlarged_value_measurable i hi).mul
        (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk (Y.grad_measurable i))).inner
          (Y.grad_measurable i))).ennreal_ofReal.lintegral_prod_right'
    · unfold U
      simp only [if_neg hi]
      exact measurable_const
  have hBU:recoveryBracket P.indices P.list.weight T U≤ENNReal.ofReal D:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans hb
    intro i hi
    filter_upwards [logTime_ae_pos T] with t ht
    unfold U
    rw [if_pos hi]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (Y.grad_ae i t (mul_nonneg hh ht.le))] with x hx
    rw [hx]
  have hWeight (i:ℕ):P.list.weight i=ENNReal.ofReal ((amplitudeLevel i)^2):=by
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  let Z (z:PhaseProduct n):=⟪A z.1 (Y.base S z),Y.base S z⟫_ℝ
  have hZm:Measurable Z:=
    (((continuous_fst.clm_apply continuous_snd).measurable.comp
      (((I k).pair.2.1.continuous.measurable.comp measurable_fst).prodMk (Y.base_measurable S))).inner
      (Y.base_measurable S))
  have hPos:= (I k).pair.2.2.1.2.2.2.1
  have hp:∀ᵐ z∂τ.prod ν,∀ v,0≤⟪A z.1 v,v⟫_ℝ:=
    Measure.quasiMeasurePreserving_fst.ae (hPos.mono fun _ hx=>hx.2.2.1)
  have hZ₀:∀ᵐ z∂τ.prod ν,0≤Z z:=hp.mono fun z hz=>hz (Y.base S z)
  have hB:(∫⁻z,ENNReal.ofReal (Z z)∂τ.prod ν)≤ENNReal.ofReal (9*D):=by
    rw [lintegral_prod_symm _ hZm.ennreal_ofReal.aemeasurable,ENNReal.ofReal_mul (by norm_num:0≤(9:ℝ))]
    apply dyadic_integral_dom_recoveryBracket P.indices T P.list.weight U hUm hBU
    intro i hi t ht
    rw [hWeight,←ENNReal.ofReal_mul (by norm_num:0≤(9:ℝ))]
    simp only [U,if_pos hi]
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hPos] with x hx
    rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have hχ₀:=risingCutoff_nonneg (1/3) (2/3) (S.second.F i (t,x))
    have hχ₁:=risingCutoff_le_one (1/3) (2/3) (S.second.F i (t,x))
    have hχV:(risingCutoff (1/3) (2/3) (S.second.F i (t,x)))^2≤9*S.second.enlargedValue i t x:=by
      by_cases hF: S.second.F i (t,x)≤1/3
      · rw [risingCutoff_zero (by norm_num) hF,zero_pow (by norm_num)]
        unfold ActualPhaseSecondMarkerData.enlargedValue
        rw [←P.phasePsiRoot_sq]
        nlinarith only [sq_nonneg (P.phasePsiRoot i t x),sq_nonneg (S.second.F i (t,x))]
      · unfold ActualPhaseSecondMarkerData.enlargedValue
        rw [←P.phasePsiRoot_sq]
        nlinarith only [hχ₀,hχ₁,mul_nonneg hχ₀ (sub_nonneg.mpr hχ₁),lt_of_not_ge hF,
          sq_nonneg (P.phasePsiRoot i t x),sq_nonneg (S.second.F i (t,x)-1/3)]
    unfold Z base phaseProductValue
    simp only [if_pos hi,map_smul,real_inner_smul_left,real_inner_smul_right]
    have hh:=mul_le_mul_of_nonneg_right hχV (mul_nonneg (sq_nonneg (amplitudeLevel i)) (hx.2.2.1 (Y.grad i (t,x))))
    nlinarith only [hh]
  have hI:Integrable Z (τ.prod ν):=
    ⟨hZm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hZ₀).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hD)).mp ((ofReal_integral_eq_lintegral_ofReal hI hZ₀).trans_le hB)
end ActualPhaseP32BaseData
end YauGap.Recovery
