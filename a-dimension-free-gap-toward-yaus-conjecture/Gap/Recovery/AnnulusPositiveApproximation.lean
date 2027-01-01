module

public import Gap.Recovery.RoundChargeRegularization
public import Gap.Recovery.RoundPositiveRoot

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def regularizedCharge {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ) (t : ℝ) (f : Amb n → ℝ) :
    Amb n → ℝ := heatApply (kernel n) t (ρ*f)*densityReciprocal D

theorem regularizedCharge_smooth (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    (hρ : ContDiff ℝ ∞ ρ) {t : ℝ} (ht : 0 < t) {f : Amb n → ℝ}
    (hf : Integrable (ρ*f) (round n)) :
    ContDiff ℝ ∞ (regularizedCharge D t f) :=
  (round_heatApply_smooth_integrable hn ht hf).mul (densityReciprocal_smooth D hρ)

theorem regularizedCharge_nonneg (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    {t : ℝ} (ht : 0 < t) {f : Amb n → ℝ} (hf : 0 ≤ᵐ[round n] f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ regularizedCharge D t f x := by
  have hPos : 0 ≤ᵐ[round n] (ρ*f) := by
    filter_upwards [hf,round_support n] with y hy hy'
    exact mul_nonneg (D.lower_pos.le.trans (D.lower_le y hy')) hy
  have hF := round_heat_apply_nonnegative_ae hn ht hx hPos
  unfold regularizedCharge
  simp only [Pi.mul_apply]
  rw [densityReciprocal_eq D hx]
  exact mul_nonneg hF (inv_nonneg.mpr (D.lower_pos.le.trans (D.lower_le x hx)))

theorem regularizedCharge_primitive (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    (hρ : ContDiff ℝ ∞ ρ) {l t M B : ℝ} (hl : 0 ≤ l) (ht : 0 < t) (hM : 0 ≤ M)
    {f : Amb n → ℝ} (hf : MemLp (ρ*f) 2 (round n)) (hb : ∀ᵐ x ∂round n, |ρ x*f x| ≤ M)
    (hB : ∀ᵐ x ∂round n, Endpoint.roundHeatPrimitive n l (ρ*f) x ≤ B)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Endpoint.roundHeatPrimitive n l (ρ*regularizedCharge D t f) x ≤ B := by
  have hI : Integrable (ρ*f) (round n) := hf.integrable (by norm_num)
  have hcont : Continuous (heatApply (kernel n) t (ρ*f)) :=
    (round_heatApply_smooth_integrable hn ht hI).continuous
  have he : ∀ y, ‖y‖ = Real.sqrt n → (ρ*regularizedCharge D t f) y = heatApply (kernel n) t (ρ*f) y := by
    intro y hy
    change ρ y*(heatApply (kernel n) t (ρ*f) y*densityReciprocal D y) = _
    rw [densityReciprocal_eq D hy]
    field_simp [(D.lower_pos.trans_le (D.lower_le y hy)).ne']
  rw [round_heat_primitive_congr hn hl (hρ.continuous.mul (regularizedCharge_smooth hn D hρ ht hI).continuous)
    hcont he hx]
  exact round_primitive_bound_after_smoothing hn hl ht hM hf hb hB hx

theorem regularizedCharge_domination (hn : 0 < n) {ρ : Amb n → ℝ} (D : RoundDensityBounds ρ)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) {p eSq V : Amb n → ℝ}
    (he : Integrable (ρ*eSq) (round n)) (hV : Integrable (ρ*V) (round n))
    (he₀ : 0 ≤ᵐ[round n] eSq) (hV₀ : 0 ≤ᵐ[round n] V)
    (hDom : ∀ᵐ y ∂round n, p y^2 ≤ C^2*eSq y*V y) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    |regularizedCharge D t p x| ≤
      C*Real.sqrt (regularizedCharge D t eSq x)*Real.sqrt (regularizedCharge D t V x) := by
  have hρ₀ : 0 ≤ᵐ[round n] ρ :=
    (round_support n).mono fun y hy => D.lower_pos.le.trans (D.lower_le y hy)
  have hO : ∀ᵐ y ∂round n, ((ρ*p) y)^2 ≤ C^2*(ρ*eSq) y*(ρ*V) y := by
    filter_upwards [hDom] with y hy
    change (ρ y*p y)^2 ≤ C^2*(ρ y*eSq y)*(ρ y*V y)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg (ρ y))).trans_eq (by ring)
  have hE : 0 ≤ᵐ[round n] (ρ*eSq) := hρ₀.mp (he₀.mono fun y hy h => mul_nonneg h hy)
  have hW : 0 ≤ᵐ[round n] (ρ*V) := hρ₀.mp (hV₀.mono fun y hy h => mul_nonneg h hy)
  have hB := round_heat_charge_domination hn ht hC he hV hE hW hO hx
  have hR : 0 ≤ densityReciprocal D x := by
    rw [densityReciprocal_eq D hx]
    exact inv_nonneg.mpr (D.lower_pos.le.trans (D.lower_le x hx))
  have hEn := round_heat_apply_nonnegative_ae hn ht hx hE
  have hVn := round_heat_apply_nonnegative_ae hn ht hx hW
  unfold regularizedCharge
  simp only [Pi.mul_apply,abs_mul,abs_of_nonneg hR,Real.sqrt_mul hEn,Real.sqrt_mul hVn]
  exact (mul_le_mul_of_nonneg_right hB hR).trans_eq (by
    calc
      _ = (C*Real.sqrt (heatApply (kernel n) t (ρ*eSq) x)*
          Real.sqrt (heatApply (kernel n) t (ρ*V) x))*(Real.sqrt (densityReciprocal D x))^2 := by
        rw [Real.sq_sqrt hR]
      _ = _ := by ring)

end YauGap.Recovery
