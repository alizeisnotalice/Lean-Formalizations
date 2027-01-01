module

public import Gap.Moving.RoundTransition
public import Gap.Moving.ObstacleHeatMeasure
public import Gap.Geometry.RoundHeatGradient

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace YauGap.Moving

open YauGap.Selection YauGap.Geometry YauGap.Heat

/-- Positive-time densities of finite laws on the physical sphere
are smooth without any absolute-continuity assumption on the law. -/
theorem measureHeat_smooth {n : ℕ} (hn : 0 < n) {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {l : ℝ} (hl : 0 < l) :
    ContDiff ℝ ∞ (measureHeat μ l) := by
  have he : measureHeat μ l = weightedHeatDensity (kernel n) μ (fun _ => 1) l := by
    funext y
    simp only [measureHeat,weightedHeatDensity,mul_one]
  rw [he]
  exact weightedHeatDensity_smooth hn hμ hl contDiff_const

/-- A sharp local gradient bound for arbitrary finite positive inputs,
using their actual half-time heat density as the sole upper bound. -/
theorem measureHeat_gradient_variance {n : ℕ} (hn : 0 < n)
    {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {l M : ℝ} (hl : 0 < l)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hBound : ∀ y, ‖y‖ = Real.sqrt n → measureHeat μ (l/2) y ≤ M) :
    l*‖gradS (measureHeat μ l) x‖^2 ≤ M*measureHeat μ l x := by
  let f := measureHeat μ (l/2)
  have hp := half_pos hl
  have hf := measureHeat_smooth hn hμ hp
  have hSmooth := (actual_heat_kernel hn).2.2.2 f hf |>.2.1 (l/2) hp
  have hEq (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      heatApply (kernel n) (l/2) f y = measureHeat μ l y := by
    have hh := measureHeat_semigroup hn hμ hp hp hy
    rw [roundTransition_integral_eq_heat hn hp hy,show l/2+l/2=l by ring] at hh
    exact hh
  have hG := gradS_eqOn_round hn hSmooth (measureHeat_smooth hn hμ hl) hEq hx
  have hs := round_heat_pointwise_gradient_variance hn hp hf hx
  rw [hG,hEq x hx,show 2*(l/2)=l by ring] at hs
  have hPos (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : 0 ≤ f y :=
    integral_nonneg_of_ae (hμ.mono fun z hz => (kernel_positive hn hp hy hz).le)
  have hb : heatApply (kernel n) (l/2) (fun y => f y^2) x ≤ M*heatApply (kernel n) (l/2) f x := by
    rw [heatApply,ite_eq_right hp.ne',heatApply,ite_eq_right hp.ne',← integral_const_mul]
    let K := kernel n (l/2) x
    have hk := (kernel_slice hn hp x).continuous
    apply integral_mono_ae ((isotropic_round_stress hn).integrable (hk.mul (hf.continuous.pow 2)))
      (((isotropic_round_stress hn).integrable (hk.mul hf.continuous)).const_mul M)
    filter_upwards [round_support n] with y hy
    have h₁ := mul_le_mul_of_nonneg_right (hBound y hy) (hPos y hy)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (kernel_positive hn hp hx hy).le
    change K y*f y^2 ≤ M*(K y*f y)
    rw [pow_two]
    exact h₂.trans_eq (by ring)
  rw [hEq x hx] at hb
  linarith only [hs,hb,sq_nonneg (measureHeat μ l x)]

end YauGap.Moving
