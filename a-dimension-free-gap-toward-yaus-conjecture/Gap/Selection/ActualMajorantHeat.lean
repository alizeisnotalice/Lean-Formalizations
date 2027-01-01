module

public import Gap.Selection.MajorantHeat
public import Gap.Core.Heat
public import Gap.Core.Hamilton

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weighted_actual_heat_density_hasDerivAt (hn : 0 < n)
    (hPair : SmoothPair ρ A) {w : Amb n → ℝ} (hw : Continuous w)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => weightedHeatDensity (Heat.kernel n) (weighted ρ) w r x)
      (∫ y, lapS (Heat.kernel n t x) y*w y ∂weighted ρ) t := by
  have hd := Heat.flow_deriv hn hPair.2.2.1 ht hw hx
  have hv : Heat.flow 1 (weighted ρ) w t x =
      ∫ y, lapS (Heat.kernel n t x) y*w y ∂weighted ρ := by
    unfold Heat.flow
    apply integral_congr_ae
    filter_upwards [hPair.2.2.1.2.1] with y hy
    have hs := Heat.series_deriv_t hn 0 0 ht (Heat.coord x y)
    have hk := Heat.kernel_heat hn hx hy ht
    have h : Heat.series n 1 0 t (Heat.coord x y) = lapS (Heat.kernel n t x) y :=
      hs.unique hk
    rw [h]
  rw [hv] at hd
  exact hd

/-- The first two bounds in (3.7), for the genuine heat flow of a smooth stress
majorant, using the actual heat equation and the actual Hamilton estimate. -/
theorem weighted_actual_heat_density_monotone (hn : 0 < n)
    (hPair : SmoothPair ρ A) {w : Amb n → ℝ} (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ x, 0 ≤ w x)
    (hGen : ∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    MonotoneOn (fun t => Real.sqrt t * Real.exp ((3/2)*t) *
      weightedHeatDensity (Heat.kernel n) (weighted ρ) w t x) (Ioi 0) := by
  apply weighted_heat_density_monotone
  intro t ht
  exact weighted_heat_density_differential hn hPair (Heat.kernel n) w hw hw₀ x ht hGen
    (Heat.kernel_slice hn ht x)
    (fun y hy => (Heat.kernel_positive hn ht hx hy).le)
    (fun y hy => Heat.complement_lower hn ht hx hy (hPair.2.2.2 y hy).2.1)
    (weighted_actual_heat_density_hasDerivAt hn hPair hw.continuous hx ht)

theorem weighted_actual_heat_density_le (hn : 0 < n)
    (hPair : SmoothPair ρ A) {w : Amb n → ℝ} (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ x, 0 ≤ w x)
    (hGen : ∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    weightedHeatDensity (Heat.kernel n) (weighted ρ) w t x ≤
      Real.exp (3/2) / Real.sqrt t * weightedHeatDensity (Heat.kernel n) (weighted ρ) w 1 x := by
  let f (t : ℝ) := weightedHeatDensity (Heat.kernel n) (weighted ρ) w t x
  have hf : 0 ≤ f t := by
    apply integral_nonneg_of_ae
    filter_upwards [hPair.2.2.1.2.1] with y hy
    exact mul_nonneg (Heat.kernel_positive hn ht hx hy).le (hw₀ y)
  have hm := weighted_actual_heat_density_monotone hn hPair hw hw₀ hGen hx ht
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) ht₁
  change Real.sqrt t * Real.exp ((3/2)*t) * f t ≤ Real.sqrt 1 * Real.exp ((3/2)*1) * f 1 at hm
  rw [Real.sqrt_one,mul_one,one_mul] at hm
  change f t ≤ Real.exp (3/2) / Real.sqrt t * f 1
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr ht)]
  calc
    f t * Real.sqrt t ≤ Real.sqrt t * Real.exp ((3/2)*t) * f t := by
      rw [mul_comm (f t), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hf (Real.one_le_exp (by positivity))) (Real.sqrt_nonneg _)
    _ ≤ _ := hm

end YauGap.Selection
