module

public import Gap.Endpoint.WeakHeatPrimitiveBound

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Heat InnerProductSpace Selection
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- The nonnegative heat primitive for a weak integrable round source. -/
def positiveHeatPrimitive (n : ℕ) (t : ℝ) (F : Amb n → ℝ) (x : Amb n) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 t, ENNReal.ofReal (heatApply (Heat.kernel n) r F x)

theorem positiveHeatPrimitive_mono_source (hn : 0 < n) {t : ℝ}
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {F G : Amb n → ℝ}
    (hF : Integrable F (round n)) (hG : Integrable G (round n))
    (hFG : F ≤ᵐ[round n] G) :
    positiveHeatPrimitive n t F x ≤ positiveHeatPrimitive n t G x := by
  unfold positiveHeatPrimitive
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with r hr
  exact ENNReal.ofReal_le_ofReal (round_heat_apply_mono_ae hn hr.1 hx hF hG hFG)

/-- If Δψ dominates the difference of two nonnegative sources, its
positive heat primitive controls the first source by the size of ψ and
the given bound for the second source. This is the weak subsolution
form of the absorption used in (10.11). -/
theorem round_heat_weak_absorption (hn : 0 < n) {t M C : ℝ} (ht : 0 < t)
    {ψ Q R L : Amb n → ℝ}
    (hψ : Integrable ψ (round n)) (hQ : Integrable Q (round n)) (hR : Integrable R (round n))
    (hL : Integrable L (round n))
    (hψ₀ : ∀ᵐ y ∂round n, 0 ≤ ψ y) (hψM : ∀ᵐ y ∂round n, ψ y ≤ M)
    (hQ₀ : ∀ᵐ y ∂round n, 0 ≤ Q y) (hR₀ : ∀ᵐ y ∂round n, 0 ≤ R y)
    (hSub : ∀ᵐ y ∂round n, Q y ≤ L y+R y)
    (hWeak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ y, ψ y*lapS g y ∂round n) = ∫ y, L y*g y ∂round n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hC : 0 ≤ C)
    (hKR : positiveHeatPrimitive n t R x ≤ ENNReal.ofReal C) :
    positiveHeatPrimitive n t Q x ≤ ENNReal.ofReal (M+C) := by
  let F := L+R
  have hF : Integrable F (round n) := hL.add hR
  have hF₀ : ∀ᵐ y ∂round n, 0 ≤ F y := (hQ₀.and hSub).mono fun _ hy => hy.1.trans hy.2
  have hw (g : Amb n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ y, ψ y*lapS g y ∂round n) = ∫ y, (F y-R y)*g y ∂round n := by
    rw [hWeak g hg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [F,Pi.add_apply,add_sub_cancel_right])
  exact (positiveHeatPrimitive_mono_source hn hx hQ hF hSub).trans
    (round_heat_weak_positive_primitive hn ht hψ hF hR hψ₀ hψM hF₀ hR₀ hx hC hw hKR)

/-- Pointwise absorption of the weak product formula for
`Δ((ζ z)²)`. The derivatives can be values of L² jets and the
Laplacian can be only L¹. -/
theorem weak_cutoff_abs_laplacian_pointwise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z ζ LapZ Lapζ L : ℝ} (dz dζ : E)
    (hz : 0 ≤ z) (hζ : 0 ≤ ζ)
    (hL : L = 2*ζ^2*z*LapZ+2*ζ^2*‖dz‖^2+2*ζ*z^2*Lapζ+
      2*z^2*‖dζ‖^2+8*ζ*z*⟪dζ,dz⟫_ℝ) :
    ζ^2*‖dz‖^2+2*ζ^2*z*|LapZ| ≤
      L+4*ζ^2*z*max (-LapZ) 0+2*ζ*z^2*|Lapζ|+14*z^2*‖dζ‖^2 := by
  have hinner := (abs_le.mp (abs_real_inner_le_norm dζ dz)).1
  have hcross := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 8*ζ*z)
  have hsq := sq_nonneg (ζ*‖dz‖-4*z*‖dζ‖)
  have habs : |LapZ| = LapZ+2*max (-LapZ) 0 := by
    rcases le_or_gt 0 LapZ with hh|hh
    · rw [abs_of_nonneg hh,max_eq_right (neg_nonpos.mpr hh)]
      ring
    · rw [abs_of_neg hh,max_eq_left (neg_nonneg.mpr hh.le)]
      ring
  have hζLap := mul_le_mul_of_nonneg_left (neg_le_abs Lapζ)
    (by positivity : 0 ≤ 2*ζ*z^2)
  rw [hL,habs]
  nlinarith only [hcross,hsq,hζLap]

end YauGap.Endpoint
