module

public import Gap.Recovery.RoundPrimitiveRegularization
public import Gap.Moving.HeatDirectionalEstimates
public import Gap.Endpoint.WeakHeatPrimitiveBound

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- Weighted Cauchy–Schwarz retains the physical charge domination
under the same positive scalar heat in all three slots. -/
theorem round_heat_charge_domination (hn : 0 < n) {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    {p F V : Amb n → ℝ} (hF : Integrable F (round n)) (hV : Integrable V (round n))
    (hF₀ : 0 ≤ᵐ[round n] F) (hV₀ : 0 ≤ᵐ[round n] V)
    (hp : ∀ᵐ y ∂round n, p y^2 ≤ C^2*F y*V y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |heatApply (kernel n) t p x| ≤
      C*Real.sqrt (heatApply (kernel n) t F x)*Real.sqrt (heatApply (kernel n) t V x) := by
  let k := kernel n t x
  have hpos : 0 ≤ᵐ[round n] k :=
    (round_support n).mono fun y hy => (kernel_positive hn ht hx hy).le
  have hPF : Integrable (fun y => C^2*(k y*F y)) (round n) :=
    (integrable_heatKernel_times hF hn ht x).const_mul _
  have hPV : Integrable (fun y => k y*V y) (round n) :=
    integrable_heatKernel_times hV hn ht x
  have hP0 : ∀ᵐ y ∂round n, 0 ≤ C^2*(k y*F y) := by
    filter_upwards [hpos,hF₀] with y hy hf
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hy hf)
  have hV0 : ∀ᵐ y ∂round n, 0 ≤ k y*V y := by
    filter_upwards [hpos,hV₀] with y hy hv
    exact mul_nonneg hy hv
  have hh : ∀ᵐ y ∂round n, (k y*p y)^2 ≤ (C^2*(k y*F y))*(k y*V y) := by
    filter_upwards [hp] with y hy
    calc
      (k y*p y)^2 = k y^2*p y^2 := by ring
      _ ≤ k y^2*(C^2*F y*V y) := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      _ = _ := by ring
  have hb := integral_abs_le_sqrt_product hPF hPV hP0 hV0 hh
  simp only [heatApply,ite_eq_right ht.ne']
  change _ ≤ C*Real.sqrt (∫ y,k y*F y ∂round n)*Real.sqrt (∫ y,k y*V y ∂round n)
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC] at hb
  exact hb

end YauGap.Recovery
