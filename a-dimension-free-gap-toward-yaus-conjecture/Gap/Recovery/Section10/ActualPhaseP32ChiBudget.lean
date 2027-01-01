module
public import Gap.Recovery.Section10.ActualPhaseP32PairRows
public import Gap.Recovery.Section10.ActualPhaseMovementGradientBound
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}


set_option maxHeartbeats 1600000 in
theorem phaseP32_chi_budgets (S:ActualPhaseP18Data P δ C hδ){φ:ℝ→ℝ}(hφ:∀v,|φ v|≤1)
    {D:ℝ}(hD:0≤D)(hχD:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤D):
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (weakFisherDensity (I k).A (S.second.enlargedValue i t) (S.second.phaseP32ChiD φ i t) x)
        ∂weighted (I k).ρ)≤ENNReal.ofReal (9*D^2*C)∧
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (r.s k*‖S.second.phaseP32ChiD φ i t x‖^2)∂round (I k).dim)≤ENNReal.ofReal (D^2*C):=by
  let τ:=weighted (I k).ρ
  let n:=(I k).dim
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  let s:=r.s k
  have hs:0≤s:=(r.scale_pos k).le
  let u:=S.second.phaseP32ChiD φ
  let V:=S.second.enlargedValue
  let g i t x:=S.second.G i (t,x)
  have hCoeff i t x:|(φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (S.second.F i (t,x)))|≤D:=by
    rw [abs_mul]
    exact (mul_le_mul (hφ _) (hχD _) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hVol i t x:‖u i t x‖^2≤D^2*‖g i t x‖^2:=by
    unfold u ActualPhaseSecondMarkerData.phaseP32ChiD
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hCoeff i t x) 2) (sq_nonneg _)
  have hStress i t:∀ᵐx∂τ,weakFisherDensity A (V i t) (u i t) x≤9*D^2*⟪A x (g i t x),g i t x⟫_ℝ:=by
    filter_upwards [(I k).pair.2.2.1.2.2.2.1] with x hx
    have hg₀:=hx.2.2.1 (g i t x)
    by_cases hu:u i t x=0
    · unfold weakFisherDensity
      rw [hu,map_zero,inner_zero_left,zero_div]
      positivity
    have hV:S.second.enlargedValue i t x≥1/9:=S.second.phaseP32_chi_support φ i t x hu
    have hV₀:0<V i t x:=lt_of_lt_of_le (by norm_num) hV
    unfold weakFisherDensity u ActualPhaseSecondMarkerData.phaseP32ChiD
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    apply (div_le_iff₀ hV₀).mpr
    have hc2: (φ (P.list.f i x)*deriv (risingCutoff (1/3) (2/3)) (S.second.F i (t,x)))^2≤D^2:=by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCoeff i t x) 2
    have h₁:=mul_le_mul_of_nonneg_right hc2 hg₀
    have h₂:=mul_le_mul_of_nonneg_left hV (mul_nonneg (mul_nonneg (by norm_num:0≤(9:ℝ)) (sq_nonneg D)) hg₀)
    nlinarith only [h₁,h₂]
  let F₁ i t:=∫⁻x,ENNReal.ofReal ⟪A x (g i t x),g i t x⟫_ℝ∂τ
  let F₂ i t:=∫⁻x,ENNReal.ofReal (s*‖g i t x‖^2)∂round n
  have hF₁(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry fun t x=>ENNReal.ofReal ⟪A x (g i t x),g i t x⟫_ℝ):=
    ((((continuous_fst.clm_apply continuous_snd).measurable.comp
      (((I k).pair.2.1.continuous.measurable.comp measurable_snd).prodMk (S.second.fields i hi).2.1)).inner
        (S.second.fields i hi).2.1).ennreal_ofReal)
  have hF₂(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry fun t x=>ENNReal.ofReal (s*‖g i t x‖^2)):=
    (((S.second.fields i hi).2.1.norm.pow_const (2:ℕ)).const_mul s).ennreal_ofReal
  have hC₁:0≤9*D^2:=by positivity
  have hC₂:0≤D^2:=sq_nonneg _
  have h1:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (weakFisherDensity A (V i t) (u i t) x)∂τ)≤ENNReal.ofReal (9*D^2)*recoveryBracket P.indices P.list.weight T F₁:=by
    rw [←recoveryBracket_const_mul P.indices P.list.weight T (F:=F₁) (fun i hi=>(hF₁ i hi).lintegral_prod_right')]
    apply recoveryBracket_mono_ae
    intro i hi
    apply ae_of_all
    intro t
    unfold F₁
    dsimp only
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hStress i t] with x hx
    rw [←ENNReal.ofReal_mul hC₁]
    exact ENNReal.ofReal_le_ofReal hx
  have h2:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (s*‖u i t x‖^2)∂round n)≤
      ENNReal.ofReal (D^2)*recoveryBracket P.indices P.list.weight T F₂:=by
    rw [←recoveryBracket_const_mul P.indices P.list.weight T (F:=F₂) (fun i hi=>(hF₂ i hi).lintegral_prod_right')]
    apply recoveryBracket_mono_ae
    intro i hi
    apply ae_of_all
    intro t
    unfold F₂
    dsimp only
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    rw [←ENNReal.ofReal_mul hC₂]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hVol i t x) hs).trans_eq (by ring))
  have hB:recoveryBracket P.indices P.list.weight T S.second.formCost≤ENNReal.ofReal C:=
    (le_trans (le_trans (le_trans le_add_self le_self_add) le_self_add) le_self_add).trans S.combinedBudget
  refine ⟨?_,?_⟩
  · exact (h1.trans (mul_le_mul' le_rfl S.phaseP18_actual_stress_budget)).trans_eq (by rw [ENNReal.ofReal_mul hC₁])
  · exact (h2.trans (mul_le_mul' le_rfl (S.second.sec10Marker_gradient_budget_of_form hB))).trans_eq
      (by rw [ENNReal.ofReal_mul hC₂])
end YauGap.Recovery
