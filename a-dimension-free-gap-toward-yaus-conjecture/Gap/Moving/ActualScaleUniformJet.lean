module

public import Gap.Moving.ActualPrimitiveGradient
public import Gap.Moving.CompactHeatMoment

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Endpoint

set_option maxHeartbeats 1100000 in
/-- At a fixed input the physical gradient and its primitive are
uniformly bounded on the whole permitted time interval. These bounds
also control the zero-time endpoint of the primitive integral. -/
theorem actual_scale_uniform_jet {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {T : ℝ} (hT : 0 < T) (hTU : 2*T ≤ ε^2/32) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      v t x ≤ K*t ∧ ‖gradS (v t) x‖ ≤ 68*K*Real.sqrt t ∧
        ‖scalePrimitiveGradient v t x‖ ≤ 136*K*Real.sqrt t := by
  let U := ε^2/32
  let d := actualScaleInput hn p pair hε b u q
  let v := movingScale s U heatCutoff d
  have hU : 0 < U := by dsimp only [U]; positivity
  obtain ⟨B,hB,hF⟩ := actual_raw_activation_density_bounded hn p pair hs hε hb hM u q hq hu
  let K := (96/95 : ℝ)*max (2*B) (s/U^49)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) ((mul_nonneg (by norm_num) hB).trans (le_max_left _ _))
  have hVL (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (t : ℝ) (ht : 0 < t) : v t x ≤ K*t := by
    have hdP (r : ℝ) (hr : 0 < r) : 0 ≤ d r x := by
      by_cases he : r ∈ Ioc 0 U
      · unfold d
        rw [actualScaleInput_eq hn p pair hε b u q he]
        exact (actualMovingDensity_positive hn p pair (b := b) hs.le hε hM u q hq hq₀ hu hr hx).le
      · exact le_of_eq (ite_eq_right he).symm
    have hdM : Measurable (fun r => d r x) := by
      have hd : ContinuousOn (fun r => actualMovingDensity hn p pair hε b u q r x) (Ioc 0 U) := fun r hr =>
        (actual_moving_normal_score hn p pair hs.le hε hb hM u q hq hu hr.1 hr.2 hx).1.1.continuousAt.continuousWithinAt
      exact hd.measurable_piecewise continuous_const.continuousOn measurableSet_Ioc
    exact movingScale_linear_bound_of_bounded_density hs hU hB ht hdM hdP (fun r hr => hF r hr x hx)
  have hU₂ (t : ℝ) (ht : t ∈ Ioc 0 T) : 2*t ≤ ε^2/32 := by linarith only [ht.2,hTU]
  have hG (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖gradS (v t) x‖ ≤ 68*K*Real.sqrt t := by
    have htU := hU₂ t ht
    have hp := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1 htU hx).1
    have hg := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht.1
      (by linarith only [htU,ht.1]) hx).1
    change t*‖gradS (v t) x‖^2 ≤ 4608*(v t x)^2 at hg
    have hv : 0 ≤ v t x := hp.le
    have hI : (Real.sqrt t*‖gradS (v t) x‖)^2 ≤ (68*v t x)^2 := by
      rw [mul_pow,Real.sq_sqrt ht.1.le]
      nlinarith only [hg,sq_nonneg (v t x)]
    have hR := Real.sqrt_pos.mpr ht.1
    apply (le_of_mul_le_mul_left ?_ hR)
    calc
      _ ≤ 68*v t x := le_of_sq_le_sq hI (mul_nonneg (by norm_num) hv)
      _ ≤ 68*(K*t) := mul_le_mul_of_nonneg_left (hVL x hx t ht.1) (by norm_num)
      _ = 68*K*(Real.sqrt t)^2 := by rw [Real.sq_sqrt ht.1.le]; ring
      _ = Real.sqrt t*(68*K*Real.sqrt t) := by ring
  refine ⟨K,hK,fun t ht x hx => ⟨hVL x hx t ht.1,hG t ht x hx,?_⟩⟩
  unfold scalePrimitiveGradient
  have hP : IntegrableOn (fun l : ℝ => (68*K)*l^(-(1/2:ℝ))) (Ioo 0 t) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff ht.1).mpr (by norm_num)).const_mul _
  calc
    _ ≤ ∫ l in Ioo 0 t, ‖l⁻¹ • gradS (v l) x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ l in Ioo 0 t, (68*K)*l^(-(1/2:ℝ)) := by
      have hI := (actual_primitive_gradient_hasDerivAt hn p pair hs hε hb hM u q hq hq₀ hu
        ht.1 (hU₂ t ht) hx).1.norm
      apply integral_mono_ae hI hP
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      have hL := hG l ⟨hl.1,hl.2.le.trans ht.2⟩ x hx
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.1.le)]
      apply (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hl.1.le)).trans_eq
      rw [Real.rpow_neg hl.1.le,← Real.sqrt_eq_rpow]
      field_simp [hl.1.ne',(Real.sqrt_pos.mpr hl.1).ne']
      rw [Real.sq_sqrt hl.1.le]
      ring
    _ = _ := by
      rw [integral_const_mul,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le ht.1.le,
        integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
      norm_num [Real.sqrt_eq_rpow]
      ring

end YauGap.Moving
