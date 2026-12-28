module
public import R552.ActualToothCauchyAlgebra
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

/-- Actual chord coercivity for radial approach to the unit circle. -/
theorem radial_unit_chord_sq {z s : ℂ} (hz : ‖z‖=1) (hs : ‖s‖=1) (r : ℝ) :
    ‖z-(r:ℂ)*s‖^2=(1-r)^2+r*‖z-s‖^2 := by
  have hz' : z.re^2+z.im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using (show Complex.normSq z=1 by rw [Complex.normSq_eq_norm_sq,hz]; norm_num)
  have hs' : s.re^2+s.im^2=1 := by
    simpa [Complex.normSq_apply,pow_two] using (show Complex.normSq s=1 by rw [Complex.normSq_eq_norm_sq,hs]; norm_num)
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,zero_mul,add_zero]
  linear_combination (1-r)*hz' + (r^2-r)*hs'

theorem radial_unit_chord_lower {z s : ℂ} (hz : ‖z‖=1) (hs : ‖s‖=1) {r : ℝ}
    (hr : 1/2≤r) : ‖z-s‖/2≤‖z-(r:ℂ)*s‖ := by
  have H := radial_unit_chord_sq hz hs r
  have H' : ‖z-s‖^2/2≤‖z-(r:ℂ)*s‖^2 := by
    nlinarith [sq_nonneg (1-r),mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖z-s‖)]
  by_contra! he
  have hpos : 0<‖z-s‖/2 := lt_of_le_of_lt (norm_nonneg _) he
  have hlt : ‖z-(r:ℂ)*s‖^2 < (‖z-s‖/2)^2 := by
    nlinarith [mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg hpos (norm_nonneg (z-(r:ℂ)*s)))]
  nlinarith [sq_nonneg ‖z-s‖]

theorem toothKernel_radial_difference {z s : ℂ} (hzs : z≠s) {r : ℝ}
    (hr : r≠1) (hden : z≠(r:ℂ)*s) :
    (toothKernel ((r:ℂ)*s) z-toothKernel s z)/((r:ℂ)-1)=
      2*z*s/((z-(r:ℂ)*s)*(z-s)) := by
  have hrC : (r:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  unfold toothKernel
  field_simp [sub_ne_zero.mpr hzs,sub_ne_zero.mpr hden,hrC]
  ring

theorem toothKernel_radial_derivative_bound {z s : ℂ} (hz : ‖z‖=1) (hs : ‖s‖=1)
    (hzs : z≠s) {r : ℝ} (hr : 1/2≤r) :
    ‖2*z*s/((z-(r:ℂ)*s)*(z-s))‖≤4/‖z-s‖^2 := by
  have h := radial_unit_chord_lower hz hs hr
  have hS : 0<‖z-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzs)
  have hR : 0<‖z-(r:ℂ)*s‖ := lt_of_lt_of_le (by positivity) h
  simp only [norm_div,norm_mul,hz,hs,mul_one]
  norm_num
  apply (div_le_div_iff₀ (mul_pos hR hS) (sq_pos_of_pos hS)).mpr
  nlinarith [mul_le_mul_of_nonneg_right h hS.le]

end R552
