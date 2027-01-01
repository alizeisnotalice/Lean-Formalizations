module

public import Gap.Endpoint.PhaseResidualSplit
public import Gap.Recovery.VolumeHOneZeroSet

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal

/-- The annular change of source has the exact residual square-root
majorant required by (M:40). If either of its two original markers
passes the cutoff threshold, the genuine enlarged positive marker
has a uniform lower bound. -/
theorem localized_phase_residual_majorant
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {B : ℝ} (hB : 0 ≤ B)
    (hχB : ∀ z, |deriv χ z| ≤ B) (hCut : ∀ y ≤ 1/3, χ y = 0)
    {w F ψ : ℝ} (hw : 0 ≤ w) (hF : 0 ≤ F) (hψ : 0 ≤ ψ)
    (hOne : w ≠ 0 → ψ = 1)
    {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hSupport : χ w ≠ 0 → c = 1) :
    let V := ψ+F^2
    let p := (χ F : ℂ)*c*z-(χ w : ℂ)*z
    (p ≠ 0 → 1/9 ≤ V) ∧ ‖p‖ ≤ (3*B)*|F-w| *Real.sqrt V := by
  intro V p
  have hLow (hp : p ≠ 0) : 1/9 ≤ V := by
    by_cases hw₀ : w = 0
    · have hW : χ w = 0 := hCut w (by rw [hw₀]; norm_num)
      have hFb : 1/3 < F := by
        by_contra! hFb
        apply hp
        simp [p,hCut F hFb,hW]
      have hF₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hFb.le 2
      unfold V
      nlinarith only [hF₂,hψ]
    · unfold V
      rw [hOne hw₀]
      nlinarith only [sq_nonneg F]
  refine ⟨hLow,?_⟩
  by_cases hp : p = 0
  · rw [hp,norm_zero]
    positivity
  have hSqrt := (Real.sqrt_le_sqrt (hLow hp))
  have hThird : Real.sqrt (1/9:ℝ) = 1/3 := by
    rw [show (1/9:ℝ)=(1/3)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/3)]
  rw [hThird] at hSqrt
  have hSplit := localized_phase_residual_split hχ (F := F) hSupport z
  change p = ((F-w : ℝ) : ℂ)*((phaseCutoffSlope χ w F : ℂ)*c*z) at hSplit
  have hP : ‖p‖ ≤ B*|F-w| := by
    rw [hSplit,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    have h₁ := mul_le_mul (phaseCutoffSlope_bounded hχB w F) hc (norm_nonneg _) hB
    have h₂ := mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hB (by norm_num))
    simpa only [mul_one,one_mul,mul_comm B] using mul_le_mul_of_nonneg_left h₂ (abs_nonneg (F-w))
  calc
    ‖p‖ ≤ B*|F-w| := hP
    _ = (3*B)*|F-w| *(1/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSqrt (by positivity)

/-- The true first derivative of either real phase component vanishes
where the coefficient itself vanishes. Thus the same positive lower
bound for the enlarged marker covers the derivative's essential
support and the value support in the annular source change. -/
theorem localized_phase_residual_weak_support {n : ℕ} (hn : 0 < n)
    {p V : Amb n → ℝ} {dp : Amb n → Amb n}
    (hp : VolumeHOne p dp) (hpm : Measurable p)
    (h : ∀ᵐ x ∂round n, p x ≠ 0 → 1/9 ≤ V x) :
    ∀ᵐ x ∂round n, p x ≠ 0 ∨ dp x ≠ 0 → 1/9 ≤ V x := by
  filter_upwards [h,volumeHOne_gradient_zero_on_value_zero hn hp hpm] with x hV hZ hx
  exact hV (hx.elim id fun hdx hpx => hdx (hZ hpx))

end YauGap.Endpoint
