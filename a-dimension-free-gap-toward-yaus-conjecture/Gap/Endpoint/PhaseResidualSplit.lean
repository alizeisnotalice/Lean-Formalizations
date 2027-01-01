module

public import Gap.Endpoint.RealHeatPairing
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set
open scoped ContDiff Topology

/-- The exact averaged derivative between the original weak marker
and its regularized value, including coincident endpoints. -/
def phaseCutoffSlope (χ : ℝ → ℝ) (w F : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, deriv χ (w+t*(F-w))

theorem phaseCutoffSlope_factor {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (w F : ℝ) :
    χ F-χ w = (F-w)*phaseCutoffSlope χ w F := by
  let f t := χ (w+t*(F-w))
  let g t := deriv χ (w+t*(F-w))*(F-w)
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hA : HasDerivAt (fun t => w+t*(F-w)) (F-w) t := by
      simpa only [one_mul,id_eq] using ((hasDerivAt_id t).mul_const (F-w)).const_add w
    exact (hχ.differentiable (by simp) (w+t*(F-w))).hasDerivAt.comp t hA
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hC : Continuous g := (hχ'.comp (continuous_const.add (continuous_id.mul_const _))).mul continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t) (hC.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1, g t) = f 1-f 0 at he
  simp only [f,one_mul,zero_mul,add_zero,add_sub_cancel] at he
  rw [← he]
  unfold g phaseCutoffSlope
  rw [intervalIntegral.integral_mul_const,mul_comm]

theorem phaseCutoffSlope_bounded {χ : ℝ → ℝ}
    {B : ℝ} (hχB : ∀ z, |deriv χ z| ≤ B) (w F : ℝ) :
    |phaseCutoffSlope χ w F| ≤ B := by
  unfold phaseCutoffSlope
  simpa only [Real.norm_eq_abs,sub_zero,mul_one,abs_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B) (f := fun t => deriv χ (w+t*(F-w))) (a := (0:ℝ)) (b := 1) (fun t _ => by simpa only [Real.norm_eq_abs] using hχB (w+t*(F-w)))

theorem phaseCutoffSlope_of_upper_level {χ : ℝ → ℝ} {b w F : ℝ}
    (hχ' : ∀ y ≤ b, deriv χ y = 0) (hw : w ≤ b) (hF : F ≤ b) :
    phaseCutoffSlope χ w F = 0 := by
  unfold phaseCutoffSlope
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  have hEq : (fun t => deriv χ (w+t*(F-w))) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1))] with t ht
    have h₁ := mul_nonneg (show 0 ≤ t from ht.1.le) (sub_nonneg.mpr hF)
    have h₂ := mul_nonneg (sub_nonneg.mpr (show t ≤ 1 from ht.2)) (sub_nonneg.mpr hw)
    exact hχ' _ (by nlinarith only [h₁,h₂])
  exact (integral_congr_ae hEq).trans (integral_zero _ _)

theorem phaseCutoffSlope_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (Function.uncurry (phaseCutoffSlope χ)) := by
  let g (z : ℝ × ℝ) (t : ℝ) := deriv χ (z.1+t*(z.2-z.1))
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (show ContDiff ℝ ((∞ : ℕ∞ω)+1) χ by simpa using hχ).deriv'
  have hA : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => p.1.1+p.2*(p.1.2-p.1.1)) := by fun_prop
  have hG : ContDiff ℝ ∞ (Function.uncurry g) := hχ'.comp hA
  have hH := hG.parametric_integral (μ := volume) (k := Icc (0:ℝ) 1) (s₀ := Ioc 0 1)
    isCompact_Icc Ioc_subset_Icc_self (measure_Ioc_lt_top.ne)
  convert hH using 1
  funext z
  exact intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)

/-- The actual regularization error in the fixed-frequency argument
(P:26), with the same multiplier at coincident markers. -/
theorem localized_phase_residual_split
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {w F : ℝ} {c : ℂ}
    (hSupport : χ w ≠ 0 → c = 1) (z : ℂ) :
    (χ F : ℂ)*c*z-(χ w : ℂ)*z =
      ((F-w : ℝ) : ℂ)*((phaseCutoffSlope χ w F : ℂ)*c*z) := by
  have hh : (χ w : ℂ)*c = χ w := by
    by_cases hx : χ w = 0
    · simp [hx]
    · rw [hSupport hx,mul_one]
  have he := congrArg Complex.ofReal (phaseCutoffSlope_factor hχ w F)
  simp only [Complex.ofReal_sub,Complex.ofReal_mul] at he
  push_cast
  linear_combination c*z*he + z*hh

end YauGap.Endpoint
