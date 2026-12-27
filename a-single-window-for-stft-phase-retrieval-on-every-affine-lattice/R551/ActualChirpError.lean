module
public import R551.ActualRadiusGeometry
@[expose] public section
noncomputable section
namespace R551
open Filter Topology
open scoped RealInnerProductSpace

theorem phase_eq_sqrt_cube {d : ℕ} (x : Space d) : phase x = Real.sqrt (radius x)^3 := by
  unfold phase
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (radius_pos x).le]
  norm_num

theorem scalar_chirp_error {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |Real.sqrt s ^ 3 - Real.sqrt r ^ 3 -
      (3/2:ℝ)*Real.sqrt r*(s-r)| ≤ (s-r)^2/Real.sqrt r := by
  let a := Real.sqrt r
  let b := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.2 hr
  have hb : 0 < b := Real.sqrt_pos.2 hs
  have ha2 : a^2=r := Real.sq_sqrt hr.le
  have hb2 : b^2=s := Real.sq_sqrt hs.le
  change |b^3-a^3-(3/2:ℝ)*a*(s-r)| ≤ (s-r)^2/a
  have h : b^3-a^3-(3/2:ℝ)*a*(s-r) = (b-a)^2*(b+a/2) := by
    rw [←ha2,←hb2]; ring
  rw [h,abs_of_nonneg (by positivity)]
  have hδ : (s-r)^2 = (b-a)^2*(b+a)^2 := by rw [←ha2,←hb2]; ring
  rw [hδ]
  apply (le_div_iff₀ ha).2
  have hcoef : (b+a/2)*a ≤ (b+a)^2 := by nlinarith
  calc (b-a)^2*(b+a/2)*a = (b-a)^2*((b+a/2)*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)

theorem actual_phase_linear_error {d : ℕ} (x t : Space d) :
    |phase (x-t)-phase x + ⟪phaseGradient x,t⟫| ≤
      (5/2:ℝ)*‖t‖^2/Real.sqrt (radius x) := by
  let r := radius x
  let s := radius (x-t)
  let a := Real.sqrt r
  have hr : 0 < r := radius_pos x
  have hs : 0 < s := radius_pos _
  have ha : 0 < a := Real.sqrt_pos.2 hr
  have ha2 : a^2=r := Real.sq_sqrt hr.le
  have h1 := scalar_chirp_error hr hs
  have h2 := radius_increment_linear x t
  have hδ := radius_increment_bound x t
  change |s-r| ≤ ‖t‖ at hδ
  have hδ2 : (s-r)^2 ≤ ‖t‖^2 := by
    rw [←sq_abs (s-r)]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have hdot : ⟪phaseGradient x,t⟫ = (3/2:ℝ)*a*(⟪x,t⟫ / r) := by
    rw [phaseGradient,real_inner_smul_left,real_inner_smul_left]
    change (3/2:ℝ)*(a⁻¹*⟪x,t⟫) = _
    rw [←ha2]; field_simp <;> ring
  rw [hdot, phase_eq_sqrt_cube, phase_eq_sqrt_cube]
  change |Real.sqrt s^3-a^3+(3/2:ℝ)*a*(⟪x,t⟫ / r)| ≤ (5/2:ℝ)*‖t‖^2/a
  rw [show Real.sqrt s^3-a^3+(3/2:ℝ)*a*(⟪x,t⟫ / r) =
    (Real.sqrt s^3-a^3-(3/2:ℝ)*a*(s-r)) +
      (3/2:ℝ)*a*(s-r+⟪x,t⟫ / r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (3/2:ℝ)*a by positivity)]
  change |s-r+⟪x,t⟫ / r| ≤ ‖t‖^2/r at h2
  calc _ ≤ (s-r)^2/a + (3/2:ℝ)*a*(‖t‖^2/r) :=
    add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ ‖t‖^2/a + (3/2:ℝ)*a*(‖t‖^2/r) :=
      add_le_add_left (div_le_div_of_nonneg_right hδ2 ha.le) _
    _ = _ := by rw [←ha2]; field_simp <;> ring

end R551
