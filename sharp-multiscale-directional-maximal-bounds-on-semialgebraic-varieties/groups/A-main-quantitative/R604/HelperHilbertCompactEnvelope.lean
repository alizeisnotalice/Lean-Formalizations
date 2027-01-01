module
public import R604.HelperHilbertCompactSine
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric Real
open scoped ENNReal ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem compactHilbertSine_bound (x:ℝ):|compactHilbertSine x|≤6:=by
  unfold compactHilbertSine
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  have hI: |∫t in (0:ℝ)..3,wideCutoffBump t*Real.sin (2*Real.pi*x*t)|≤3:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=3) (C:=1)
      (f:=fun t:ℝ=>wideCutoffBump t*Real.sin (2*Real.pi*x*t)) (fun t _=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wideCutoffBump.nonneg' t)]
        exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (wideCutoffBump.nonneg' t)).trans (by simpa using wideCutoffBump.le_one (x:=t)))
    simpa [Real.norm_eq_abs] using h
  nlinarith

theorem compactHilbertSine_deriv_error_bound:
    ∃C:ℝ,0≤C∧∀x:ℝ,x≠0→|compactHilbertSine x-(Real.pi*x)⁻¹|≤C/x^2:=by
  let D:=∫t in (0:ℝ)..3,|deriv (deriv wideCutoffBump) t|
  have hD:0≤D:=intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>abs_nonneg _)
  refine ⟨2*D,by positivity,?_⟩
  intro x hx
  have hI:|∫t in (0:ℝ)..3,deriv (deriv wideCutoffBump) t*Real.sin (2*Real.pi*x*t)|≤D:=by
    change ‖∫t in (0:ℝ)..3,deriv (deriv wideCutoffBump) t*Real.sin (2*Real.pi*x*t)‖≤D
    apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num: (0:ℝ)≤3)).trans
    unfold D
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((wideCutoff_second_continuous.mul (by fun_prop)).norm.intervalIntegrable _ _)
      (wideCutoff_second_continuous.abs.intervalIntegrable _ _)
    intro t ht
    change ‖deriv (deriv wideCutoffBump) t*Real.sin (2*Real.pi*x*t)‖≤_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [compactHilbertSine_asymptotic x hx,abs_mul,abs_mul,abs_of_nonpos (by norm_num:-(2:ℝ)≤0),neg_neg,abs_of_nonneg (sq_nonneg _)]
  have hp:1≤(2*Real.pi)^2:=by nlinarith [Real.pi_gt_three]
  have hx2:0<x^2:=sq_pos_of_ne_zero hx
  have hInv:(2*Real.pi*x)⁻¹^2≤(x^2)⁻¹:=by
    rw [inv_pow]
    apply (inv_le_inv₀ (by positivity:0<(2*Real.pi*x)^2) hx2).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg x)]
  rw [div_eq_mul_inv]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hInv (by norm_num:0≤(2:ℝ))) hI (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem compactHilbertSine_error_radial:
    ∃C:ℝ,0≤C∧∀x:ℝ,‖sharpHilbertKernel 1 x-(compactHilbertSine x:ℂ)‖≤C*radialEnvelope 1 x:=by
  obtain ⟨C,hC,H⟩:=compactHilbertSine_deriv_error_bound
  refine ⟨12+2*C,by positivity,?_⟩
  intro x
  by_cases hx:1 < |x|
  · have hz:x≠0:=by intro hh;subst x;norm_num at hx
    rw [sharpHilbertKernel,if_pos hx,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    apply (H x hz).trans
    unfold radialEnvelope
    rw [mul_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hz) (by positivity:0<(1:ℝ)^2+x^2)).mpr
    have hX:1≤x^2:=by nlinarith [sq_abs x]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hX)]
  · rw [sharpHilbertKernel,if_neg hx,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    apply (compactHilbertSine_bound x).trans
    unfold radialEnvelope
    rw [mul_one_div]
    have hX:x^2≤1:=by nlinarith [sq_abs x,le_of_not_gt hx,abs_nonneg x]
    apply (le_div_iff₀ (by positivity:0<1^2+x^2)).mpr
    nlinarith

end
end R604
