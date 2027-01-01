module

public import Gap.Moving.AuxiliaryHeatGradient
public import Gap.Moving.PositiveDerivativeMoment
public import Gap.Moving.ActualCentralLinear

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace YauGap.Moving

set_option maxHeartbeats 950000 in
/-- Before the true cutoff time the auxiliary derivative has a uniformly
bounded weighted moment on the central moving scale. -/
theorem actual_auxiliary_time_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {t L C₀ : ℝ} (ht : 0 < t) (hC : 0 < C₀) (htL : t ≤ L) (hL : L ≤ 2*cutoffTime t)
    (htU : 2*t ≤ ε^2/32) (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let C := auxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
    let Q := fun l => l*stressHeatApply (weighted ρ) (auxiliaryQuartic C l p (G l)) l x
    v t x ≤ C₀*s →
      IntervalIntegrable (fun l => ((t/l)^96)*deriv Q l) volume t L ∧
      (∀ l ∈ Icc t L, 0 ≤ deriv Q l) ∧
      (∫ l in t..L, ((t/l)^96)*deriv Q l) ≤ (5/2)*v t x := by
  let U := ε^2/32
  let θ := ε^2
  let C := auxiliaryCorrectionCoeff ε
  let d := actualScaleInput hn p pair hε b u q
  let m := fun l => saturatedScale s U heatCutoff d l x
  let v := movingScale s U heatCutoff d
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let H := actualMovingDensity hn p pair hε b u q
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
  let R := fun l => auxiliaryQuartic C l p (G l)
  let HR := fun l => stressHeatApply τ (R l) l x
  let Q := fun l => l*HR l
  let W := obstacleWeight b (weightedH2Value p u)
  change v t x ≤ C₀*s → IntervalIntegrable (fun l => (t/l)^96*deriv Q l) volume t L ∧
    (∀ l ∈ Icc t L, 0 ≤ deriv Q l) ∧ (∫ l in t..L, (t/l)^96*deriv Q l) ≤ (5/2)*v t x
  intro hv
  have hC₀ : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hLU : 2*L ≤ ε^2/32 := by linarith only [hL,hCut]
  have hL₀ := ht.trans_le htL
  have hLM (l : ℝ) (hl : l ∈ Icc t L) : 0 < l ∧ 2*l ≤ U :=
    ⟨ht.trans_le hl.1, by dsimp only [U]; linarith only [hl.2,hLU]⟩
  have hrM : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hy h
    exact hy.trans_le h
  have hQ (l : ℝ) (hl : l ∈ Icc t L) : HasDerivAt Q (deriv Q l) l ∧
      0 ≤ Q l ∧ 0 ≤ deriv Q l := by
    have hl₀ := (hLM l hl).1
    have hεl : l ≤ ε^2/32 := by have h := (hLM l hl).2; dsimp only [U] at h; linarith only [hl₀,h]
    have hh := auxiliary_only_heat_score hn p pair (pow_pos hε 2) hC₀ hM
      (abs_nonneg (weightedH2Value p q)) hrM hl₀ hεl hx
    change HasDerivAt HR _ l ∧ 0 ≤ HR l ∧ _ ∧ _ ≤ deriv HR l at hh
    have hHRp : 0 ≤ deriv HR l := (div_nonneg (mul_nonneg (by norm_num) hh.2.1) hl₀.le).trans hh.2.2.2
    have he := (hasDerivAt_id l).mul hh.1.differentiableAt.hasDerivAt
    change HasDerivAt Q (1*HR l+l*deriv HR l) l at he
    exact ⟨he.deriv.symm ▸ he,mul_nonneg hl₀.le hh.2.1,
      he.deriv.symm ▸ add_nonneg (mul_nonneg zero_le_one hh.2.1) (mul_nonneg hl₀.le hHRp)⟩
  have hw : ∀ l ∈ Icc t L, Q l ≤ m l := by
    intro l hl
    have hl₀ := (hLM l hl).1
    have heGM := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hrM
    have hRi : Integrable (R l) τ := (obstacleWeight_integrable p pair (G l) 0 M heGM).const_mul _
    have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
      filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y hy hz
      exact hy.trans ((le_abs_self _).trans hz)
    have hWi := obstacleWeight_integrable p pair u b M huM
    have hHR : HR l ≤ H l x := by
      apply stressHeatApply_mono hn hl₀ hx pair.2.2.1.2.1 hRi (hWi.add hRi)
      exact ae_of_all _ fun y => le_add_of_nonneg_left (show 0 ≤ W y from obstacleWeight_nonneg _ _ _)
    have hM := (actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
      ht hC htU hCut htSmall hSmall hx hv l ⟨hl₀,hl.2.trans hL⟩).2
    change m l = l*H l x at hM
    rw [hM]
    exact mul_le_mul_of_nonneg_left hHR hl₀.le
  have hMoment := positive_derivative_interval_moment ht htL (fun l hl => (hQ l hl).1)
    (fun l hl => (hQ l hl).2.2)
  have hdH (l : ℝ) (hl : l ∈ Ioc 0 U) : d l x = H l x := actualScaleInput_eq hn p pair hε b u q hl
  have hdP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
    by_cases hi : l ∈ Ioc 0 U
    · rw [hdH l hi]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right hi).symm
  have hdM : Measurable (fun l => d l x) := by
    have hc : ContinuousOn (fun l => H l x) (Ioc 0 U) := fun l hl =>
      (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
    exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  have hMi : IntegrableOn (fun l => m l/l^97) (Ioi t) :=
    saturatedScale_integrable (U := U) hs hdP hdM ht
  have hM₀ : 0 ≤ᵐ[volume.restrict (Ioi t)] fun l => m l/l^97 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl₀ := ht.trans hl
    have hc := scaleCeiling_pos hs hl₀
    have hh : 0 ≤ m l := by
      by_cases hU' : l ≤ U
      · dsimp only [m,saturatedScale]
        rw [ite_eq_left hU']
        exact mul_nonneg hc.le (heatCutoff_nonneg (div_nonneg (mul_nonneg hl₀.le (hdP l hl₀)) hc.le))
      · dsimp only [m,saturatedScale]
        rw [ite_eq_right hU']
        exact hc.le
    exact div_nonneg hh (pow_nonneg hl₀.le _)
  have hQi : IntegrableOn (fun l => Q l/l^97) (Ioc t L) :=
    (((show ContinuousOn Q (Icc t L) from fun l hl => (hQ l hl).1.continuousAt.continuousWithinAt).div
      (continuousOn_id.pow 97) (fun l hl => pow_ne_zero _ (ht.trans_le hl.1).ne')).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hSub : Ioc t L ⊆ Ioi t := fun _ hl => hl.1
  have hIn : (∫ l in t..L, Q l/l^97) ≤ ∫ l in Ioi t, m l/l^97 := by
    rw [intervalIntegral.integral_of_le htL]
    refine (integral_mono_ae hQi (hMi.mono_set hSub) ?_).trans
      (setIntegral_mono_set hMi hM₀ (ae_of_all _ hSub))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact div_le_div_of_nonneg_right (hw l ⟨hl.1.le,hl.2⟩) (pow_nonneg (ht.trans hl.1).le _)
  have hPart : (96*t^96)*(∫ l in t..L, Q l/l^97) ≤ v t x :=
    mul_le_mul_of_nonneg_left hIn (by positivity)
  have hSizeL : (t/L)^96*Q L ≤ (3/2)*v t x := by
    have hLin := (actual_central_early_linear hn p pair hs hε hb hM u q hq hq₀ hu
      ht hC htU hCut htSmall hSmall hx hv L ⟨hL₀,hL⟩).1
    have hML := actual_raw_scale_small_ceiling_with_budget hn p pair hs hε hb hM u q hq hq₀ hu
      hL₀ (by linarith only [hL₀,hLU]) hx hLin
    have hmL : m L ≤ (3/2)*v L x := by
      have hEq : m L = L*H L x := hML.1.2
      exact hEq ▸ hML.2
    refine (mul_le_mul_of_nonneg_left ((hw L (right_mem_Icc.mpr htL)).trans hmL)
      (pow_nonneg (div_nonneg ht.le hL₀.le) _)).trans ?_
    have hh := (actual_log_scale_time_drift hn p pair hs hε hb hM u q hq hq₀ hu ht htL hLU hx).2
    have hp := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1
    have hpL := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hL₀ hLU hx).1
    have hZ : 0 < L/t := div_pos hL₀ ht
    have hV : v L x ≤ v t x*(L/t)^96 := by
      apply (Real.log_le_log_iff hpL (mul_pos hp (pow_pos hZ _))).mp
      rw [Real.log_mul hp.ne' (pow_ne_zero _ hZ.ne'),Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      exact (sub_le_iff_le_add.mp hh).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by norm_num))
      (pow_nonneg (div_nonneg ht.le hL₀.le) _)).trans_eq ?_
    rw [div_pow,div_pow]
    field_simp [ht.ne',hL₀.ne']
    <;> ring
  have hFi : IntervalIntegrable (fun l => (t/l)^96*deriv Q l) volume t L := by
    apply (hMoment.1.const_mul (t^96)).congr
    intro l _
    change t^96*(deriv Q l/l^96) = (t/l)^96*deriv Q l
    rw [div_pow]
    ring
  have hVal : (∫ l in t..L, (t/l)^96*deriv Q l) =
      (t/L)^96*Q L-Q t+(96*t^96)*(∫ l in t..L, Q l/l^97) := by
    have he : (∫ l in t..L, (t/l)^96*deriv Q l) = ∫ l in t..L, t^96*(deriv Q l/l^96) := by
      apply intervalIntegral.integral_congr
      intro l _
      change (t/l)^96*deriv Q l = t^96*(deriv Q l/l^96)
      rw [div_pow]
      ring
    rw [he,intervalIntegral.integral_const_mul,hMoment.2]
    field_simp [ht.ne',hL₀.ne']
    <;> ring
  refine ⟨hFi,fun l hl => (hQ l hl).2.2,?_⟩
  rw [hVal]
  linarith only [hSizeL,hPart,(hQ t (left_mem_Icc.mpr htL)).2.1]

end YauGap.Moving
