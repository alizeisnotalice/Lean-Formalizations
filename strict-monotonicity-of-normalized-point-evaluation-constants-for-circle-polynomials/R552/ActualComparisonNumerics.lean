module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Real BigOperators

theorem actual_log_pi_half_upper : Real.log (Real.pi/2)<(113/250:ℝ) := by
  have he : (11/7:ℝ)<Real.exp (113/250:ℝ) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤113/250) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  linarith [Real.pi_lt_d4]

theorem actual_exp_one_twenty_eight_lower : (25/7:ℝ)<Real.exp (32/25:ℝ) := by
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤32/25) 8)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem actual_negative_entropy_point {s : ℝ} (hs : 0<s) :
    -s*Real.log s<(7/25:ℝ)*(1+s) := by
  have hlog : Real.log (25/7:ℝ)<(32/25:ℝ) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 actual_exp_one_twenty_eight_lower
  have hg := Real.log_le_sub_one_of_pos (show 0<(7/25:ℝ)/s by positivity)
  rw [Real.log_div (by norm_num) hs.ne',
    show (7/25:ℝ)=(25/7:ℝ)⁻¹ by norm_num,Real.log_inv] at hg
  have h := mul_le_mul_of_nonneg_right hg hs.le
  have h' := mul_lt_mul_of_pos_right hlog hs
  have he : ((25/7:ℝ)⁻¹/s)*s=(7/25:ℝ) := by field_simp
  rw [sub_mul,sub_mul,he,one_mul] at h
  nlinarith

theorem actual_degree_two_scalar_entropy {p : ℝ} (hp : 2≤p) :
    (32/25:ℝ)-3/(4*p+6) < (2*p-3/4)/(p+1) := by
  rw [lt_div_iff₀ (by linarith : 0<p+1)]
  have hp' : 0<4*p+6 := by linarith
  apply (mul_lt_mul_iff_right₀ hp').mp
  field_simp <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0≤p by linarith)]

end R552
