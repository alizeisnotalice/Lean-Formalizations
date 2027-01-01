module

public import Gap.Moving.ActualPrimitiveTime
public import Gap.Moving.RadialPrimitiveGradient

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Endpoint

/-- The physical primitive has the actual Bochner gradient from its weak
heat construction, realized by a differentiable radial extension. -/
theorem actual_primitive_radial_gradient {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let V := fun y => scalePrimitive v t (physicalRadial n y)
    DifferentiableAt ℝ V x ∧ gradS V x = scalePrimitiveGradient v t x := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let H := actualMovingDensity hn p pair hε b u q
  let J := Ioo (0:ℝ) t
  let μ := volume.restrict J
  let F := fun l y => (l⁻¹ : ℝ)*v l y
  have hU : 0 < U := by dsimp only [U]; positivity
  have htLt : t < U := by dsimp only [U]; linarith only [ht,htU]
  have hlU (l : ℝ) (hl : l ∈ J) : 2*l ≤ U := by dsimp only [U]; linarith only [htU,hl.2]
  have hlU' (l : ℝ) (hl : l ∈ J) : l < U := hl.2.trans htLt
  have hdH (l : ℝ) (hl : l ∈ Ioc 0 U) (y : Amb n) : d l y = H l y := actualScaleInput_eq hn p pair hε b u q hl
  obtain ⟨B,hB,hF⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  let K := (96/95 : ℝ)*max (2*B) (s/U^49)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hB).trans (le_max_left _ _))
  have hVL (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (l : ℝ) (hl : 0 < l) : v l y ≤ K*l := by
    have hdP (r : ℝ) (hr : 0 < r) : 0 ≤ d r y := by
      by_cases he : r ∈ Ioc 0 U
      · rw [hdH r he y]
        exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hr hy).le
      · exact le_of_eq (ite_eq_right he).symm
    have hdM : Measurable (fun r => d r y) := by
      have hd : ContinuousOn (fun r => H r y) (Ioc 0 U) := fun r hr =>
        (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hr.1 hr.2 hy).1.1.continuousAt.continuousWithinAt
      exact hd.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
    exact movingScale_linear_bound_of_bounded_density hs hU hB hl hdM hdP (fun r hr => hF r hr y hy)
  have hVal (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : Integrable (fun l => F l y) μ := by
    have hcont : ContinuousOn (fun l => F l y) J := by
      intro l hl
      have hv := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu hl.1 (hlU' l hl) hy
      exact ((continuousAt_id.inv₀ hl.1.ne').mul hv.continuousAt).continuousWithinAt
    have hi : Integrable (fun _ : ℝ => K) μ := (integrableOn_const (measure_Ioo_lt_top.ne) (C := K))
    apply hi.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl
    have hp := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 (hlU l hl) hy).1
    change ‖l⁻¹*v l y‖ ≤ K
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hl.1.le) hp.le)]
    exact (mul_le_mul_of_nonneg_left (hVL y hy l hl.1) (inv_nonneg.mpr hl.1.le)).trans_eq (by
      rw [← mul_assoc,mul_comm l⁻¹ K,mul_assoc,inv_mul_cancel₀ hl.1.ne',mul_one])
  have hLin (l : ℝ) (hl : l ∈ J) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      gradS (F l) y = l⁻¹ • gradS (v l) y ∧ DifferentiableAt ℝ (F l) y := by
    have hDs := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 (hlU' l hl).le hy).2.2.1 y
    have hd := hDs.hasFDerivAt.const_smul l⁻¹
    change HasFDerivAt (F l) _ y at hd
    refine ⟨?_,hd.differentiableAt⟩
    unfold gradS gradient
    rw [hd.fderiv,map_smul,map_smul]
  have hG : AEStronglyMeasurable (fun l => gradS (F l) x) μ := by
    have hc : ContinuousOn (fun l => l⁻¹ • gradS (v l) x) J := by
      intro l hl
      exact ((continuousAt_id.inv₀ hl.1.ne').smul
        (actual_moving_gradient_hasDerivAt hn p pair (b := b) hs hε hM u q hq hu hl.1 (hlU' l hl) x).continuousAt).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_Ioo).congr
      ((ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono fun l hl => (hLin l hl x hx).1.symm)
  let D := fun l => (68*K)*l^(-(1/2 : ℝ))
  have hD : Integrable D μ :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)).const_mul _
  have hGD : ∀ᵐ l ∂μ, ∀ y, ‖y‖ = Real.sqrt n → ‖gradS (F l) y‖ ≤ D l := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo] with l hl y hy
    have hp := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 (hlU l hl) hy).1
    have hg := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1 (hlU' l hl).le hy).1
    change l*‖gradS (v l) y‖^2 ≤ 4608*(v l y)^2 at hg
    have hr := Real.sqrt_pos.mpr hl.1
    have he : ‖gradS (v l) y‖ ≤ 68*(v l y)/Real.sqrt l := by
      apply (le_div_iff₀ hr).mpr
      have hq : (‖gradS (v l) y‖*Real.sqrt l)^2 ≤ (68*v l y)^2 := by
        rw [mul_pow,Real.sq_sqrt hl.1.le,mul_comm (‖gradS (v l) y‖^2)]
        nlinarith only [hg,sq_nonneg (v l y)]
      exact le_of_sq_le_sq hq (mul_nonneg (by norm_num) hp.le)
    rw [(hLin l hl y hy).1,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.1.le)]
    have h₁ := mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hVL y hy l hl.1) (by norm_num)) hr.le)) (inv_nonneg.mpr hl.1.le)
    refine h₁.trans_eq ?_
    dsimp only [D]
    rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow]
    field_simp [hl.1.ne',hr.ne']
  have hDeriv : ∀ᵐ l ∂μ, ∀ y, ‖y‖ = Real.sqrt n → DifferentiableAt ℝ (F l) y :=
    (ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono fun l hl y hy => (hLin l hl y hy).2
  have h := radial_time_integral_grad hn hx hVal hG hGD hD hDeriv
  have hV : (fun y => ∫ l, F l (physicalRadial n y) ∂μ) =
      fun y => scalePrimitive v t (physicalRadial n y) := by
    funext y
    apply integral_congr_ae
    exact ae_of_all _ fun l => by dsimp only [F]; ring
  rw [hV] at h
  refine ⟨h.1,h.2.trans (integral_congr_ae ?_)⟩
  exact (ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioo).mono fun l hl => (hLin l hl x hx).1

end YauGap.Moving
