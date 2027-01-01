module

public import Gap.Moving.ActualPrimitiveTime

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Endpoint

/-- The moving primitive is finite at the zero endpoint, with its
unconditional lower comparison and ordinary time derivative. -/
theorem actual_primitive_value_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    IntegrableOn (fun l => v l x/l) (Ioo 0 t) ∧
      HasDerivAt (fun l => scalePrimitive v l x) (v t x/t) t ∧
      v t x/96 ≤ scalePrimitive v t x := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  let H := fun l => actualMovingDensity hn p pair hε b u q l x
  let F := fun l => v l x/l
  have hU : 0 < U := by dsimp only [U]; positivity
  have htLt : t < U := by dsimp only [U]; linarith only [ht,htU]
  have hHd (l : ℝ) (hl : l ∈ Ioc 0 U) : d l x = H l := actualScaleInput_eq hn p pair hε b u q hl
  have hP (l : ℝ) (hl : 0 < l) : 0 ≤ d l x := by
    by_cases he : l ∈ Ioc 0 U
    · rw [hHd l he]
      exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hl hx).le
    · exact le_of_eq (ite_eq_right he).symm
  have hD : Measurable (fun l => d l x) := by
    have hd : ContinuousOn H (Ioc 0 U) := fun l hl =>
      (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hl.1 hl.2 hx).1.1.continuousAt.continuousWithinAt
    exact hd.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
  obtain ⟨B,hB,hF⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  let K := (96/95 : ℝ)*max (2*B) (s/U^49)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hB).trans (le_max_left _ _))
  have hVL (l : ℝ) (hl : 0 < l) : v l x ≤ K*l :=
    movingScale_linear_bound_of_bounded_density hs hU hB hl hD hP (fun r hr => hF r hr x hx)
  have hFC (l : ℝ) (hl : 0 < l) (hlU : l < U) : ContinuousAt F l :=
    (actual_moving_scale_hasDerivAt hn p pair (b := b) hs hε hb hM u q hq hu hl hlU hx).continuousAt.div
      continuousAt_id hl.ne'
  have hPos (l : ℝ) (hl : l ∈ Ioc 0 t) : 0 < v l x :=
    (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hl.1
      (by linarith only [htU,hl.2]) hx).1
  have hInt : IntegrableOn F (Ioo 0 t) := by
    have hR : IntegrableOn (fun _ : ℝ => K) (Ioo 0 t) := integrableOn_const measure_Ioo_lt_top.ne
    have hFc : ContinuousOn F (Ioo 0 t) := fun l hl => (hFC l hl.1 (hl.2.trans htLt)).continuousWithinAt
    apply hR.mono' (hFc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with l hl
    change ‖v l x/l‖ ≤ K
    rw [Real.norm_of_nonneg (div_nonneg (hPos l ⟨hl.1,hl.2.le⟩).le hl.1.le)]
    exact (div_le_iff₀ hl.1).mpr (hVL l hl.1)
  have hIoc : IntegrableOn F (Ioc 0 t) := by
    change Integrable F (volume.restrict (Ioc 0 t))
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hInt
  have hIntI : IntervalIntegrable F volume 0 t := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hIoc
  have hder := intervalIntegral.integral_hasDerivAt_right hIntI
    (ContinuousAt.stronglyMeasurableAtFilter (s := Ioo 0 U) (isOpen_Ioo)
      (fun l hl => hFC l hl.1 hl.2) t ⟨ht,htLt⟩) (hFC t ht htLt)
  have hEq : (fun r => scalePrimitive v r x) =ᶠ[𝓝 t] (fun r => ∫ l in 0..r, F l) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    change scalePrimitive v r x = _
    rw [intervalIntegral.integral_of_le hr.le,scalePrimitive,restrict_Ioo_eq_restrict_Ioc]
  refine ⟨hInt,hder.congr_of_eventuallyEq hEq,?_⟩
  have hLower (l : ℝ) (hl : l ∈ Ioo 0 t) : v t x*(l/t)^(96:ℝ) ≤ v l x := by
    apply scale_power_lower hl.1 hl.2.le
    intro r hr
    have hr₁ := hl.1.trans_le hr.1
    have hr₂ := hr.2.trans_lt htLt
    have hrU : 2*r ≤ ε^2/32 := by linarith only [hr.2,htU]
    have h := actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu hr₁ hrU hx
    have hd := actual_moving_scale_hasDerivAt hn p pair hs hε hb hM u q hq hu hr₁ hr₂ hx
    exact ⟨h.1,(hd.log h.1.ne').differentiableAt,h.2.1.2⟩
  have hP (l : ℝ) (hl : l ∈ Ioo 0 t) : v t x*(l/t)^(96:ℝ)/l = (v t x/t^96)*l^95 := by
    rw [show (l/t)^(96:ℝ) = (l/t)^(96:ℕ) from Real.rpow_natCast (l/t) 96,div_pow]
    field_simp [hl.1.ne',ht.ne']
  have hPoly : IntegrableOn (fun l => (v t x/t^96)*l^95) (Ioo 0 t) := by
    have hc : Continuous (fun l : ℝ => (v t x/t^96)*l^95) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := t))).mono_set
      Ioo_subset_Icc_self
  have hi := hPoly.congr_fun (fun l hl => (hP l hl).symm) measurableSet_Ioo
  have hc (l : ℝ) (hl : l ∈ Ioo 0 t) : v t x*(l/t)^(96:ℝ)/l ≤ F l :=
    div_le_div_of_nonneg_right (hLower l hl) hl.1.le
  have hIntM := setIntegral_mono_on hi hInt measurableSet_Ioo hc
  change _ ≤ ∫ l in Ioo 0 t, F l
  refine (le_of_eq ?_).trans hIntM
  rw [setIntegral_congr_fun measurableSet_Ioo hP,integral_const_mul,restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le ht.le,integral_pow]
  norm_num
  field_simp [ht.ne']
  rfl

end YauGap.Moving
