module
public import R551.MatchSequence
public import R551.ActualSchwartzWindow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
noncomputable section
namespace R551
open Filter Topology
open scoped RealInnerProductSpace

theorem radius_sq {d : ℕ} (x : Space d) : radius x ^ 2 = 1 + ‖x‖^2 :=
  Real.sq_sqrt (by positivity)

theorem radius_le_norm_add_one {d : ℕ} (x : Space d) : radius x ≤ ‖x‖+1 := by
  apply Real.sqrt_le_iff.2
  exact ⟨by positivity,by nlinarith [norm_nonneg x]⟩

theorem radius_dist_le {d : ℕ} (x y : Space d) : |radius x - radius y| ≤ ‖x-y‖ := by
  have hx := radius_pos x
  have hy := radius_pos y
  have hsum : 0 < radius x + radius y := by positivity
  have hn : |‖x‖-‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le _ _
  have hfactor : (radius x-radius y)*(radius x+radius y) =
      (‖x‖-‖y‖)*(‖x‖+‖y‖) := by
    nlinarith [radius_sq x,radius_sq y]
  have h : |radius x-radius y| *(radius x+radius y) ≤ ‖x-y‖*(radius x+radius y) := by
    rw [←abs_of_nonneg hsum.le,←abs_mul,hfactor,abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)),
      abs_of_nonneg hsum.le]
    exact mul_le_mul hn (add_le_add (norm_le_radius x) (norm_le_radius y))
      (by positivity) (by positivity)
  exact le_of_mul_le_mul_right h hsum

theorem radius_increment_bound {d : ℕ} (x t : Space d) :
    |radius (x-t)-radius x| ≤ ‖t‖ := by
  simpa using radius_dist_le (x-t) x

/-- Exact rationalized first-order radius identity; the error is quadratic
in the displacement and inverse-linear in the actual smoothed radius. -/
theorem radius_increment_linear {d : ℕ} (x t : Space d) :
    |radius (x-t)-radius x + ⟪x,t⟫ / radius x| ≤ ‖t‖^2 / radius x := by
  let r := radius x
  let s := radius (x-t)
  have hr : 0 < r := radius_pos x
  have hδ : |s-r| ≤ ‖t‖ := radius_increment_bound x t
  have heq : 2*r*(s-r)+ (s-r)^2 = ‖t‖^2 - 2*⟪x,t⟫ := by
    have h := radius_sq (x-t)
    rw [norm_sub_sq (𝕜:=ℝ)] at h
    have h' := radius_sq x
    change s^2 = _ at h
    change r^2 = _ at h'
    change s^2 = 1 + (‖x‖^2 - 2*⟪x,t⟫ + ‖t‖^2) at h
    nlinarith
  have hid : s-r+⟪x,t⟫ / r = (‖t‖^2-(s-r)^2)/(2*r) := by
    field_simp
    nlinarith
  change |s-r+⟪x,t⟫ / r| ≤ ‖t‖^2/r
  rw [hid,abs_div,abs_of_pos (show 0 < 2*r by positivity)]
  have hsq : (s-r)^2 ≤ ‖t‖^2 := by
    rw [←sq_abs (s-r)]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  nlinarith [sq_nonneg (s-r)]

end R551
