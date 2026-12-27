module

public import EuclideanBallJN.Moments
public import EuclideanBallJN.Reduction

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

def ramp (x : ℝ) := max 0 (min 1 x)

theorem ramp_lip : LipschitzWith 1 ramp :=
  (LipschitzWith.id.const_min _).const_max _

theorem ramp_dist (x y : ℝ) : |ramp x - ramp y| ≤ |x-y| := by
  simpa [Real.dist_eq] using ramp_lip.dist_le_mul x y

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

theorem ramp_le (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem ramp_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
  simp [ramp, min_eq_left hx]

def profile (b l x : ℝ) := max 0 (log b - log (max l x))

variable {b l x y r : ℝ}

theorem profile_cont (b : ℝ) (hl : 0 < l) : Continuous (profile b l) := by
  unfold profile
  exact continuous_const.max (continuous_const.sub
    ((continuous_const.max continuous_id).log (fun x => (lt_max_of_lt_left hl).ne')))

theorem profile_nonneg (b l x : ℝ) : 0 ≤ profile b l x := le_max_left _ _

theorem profile_bound (hl : 0 < l) (hlb : l ≤ b) (x : ℝ) :
    profile b l x ≤ log b - log l := by
  exact max_le (sub_nonneg.mpr (log_le_log hl hlb))
    (sub_le_sub_left (log_le_log hl (le_max_left _ _)) _)

theorem profile_zero (hb : 0 < b) (hx : b ≤ x) : profile b l x = 0 :=
  max_eq_left (sub_nonpos.mpr (log_le_log hb (hx.trans (le_max_right _ _))))

theorem profile_top (hl : 0 < l) (hlb : l ≤ b) (hx : x ≤ l) :
    profile b l x = log b - log l := by
  rw [profile, max_eq_left hx, max_eq_right (sub_nonneg.mpr (log_le_log hl hlb))]

theorem profile_mul (hb : 0 < b) (hr : 0 < r) (hx : r ≤ x) :
    r * profile b l x ≤ b := by
  have h := hr.trans_le (hx.trans (le_max_right l x))
  rw [profile, mul_max_of_nonneg _ _ hr.le, mul_zero]
  refine max_le hb.le ?_
  rw [← log_div hb.ne' h.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_self (div_nonneg hb.le h.le)) hr.le).trans
    (by rw [← mul_div_assoc, div_le_iff₀ h, mul_comm r]
        exact mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) hb.le)

theorem profile_diff (b l x y : ℝ) :
    |profile b l x - profile b l y| ≤ |log (max l x) - log (max l y)| := by
  have h : LipschitzWith 1 (fun x : ℝ => max 0 x) := LipschitzWith.id.const_max _
  have H := h.dist_le_mul (log b - log (max l x)) (log b - log (max l y))
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at H
  rw [show log b - log (max l x) - (log b - log (max l y)) =
    log (max l y) - log (max l x) by ring, abs_sub_comm (log _)] at H
  exact H

theorem log_sub_bound (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    log x - log y ≤ |x-y| / r := by
  have hx' := hr.trans_le hx
  have hy' := hr.trans_le hy
  rw [← log_div hx'.ne' hy'.ne']
  refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans ?_
  rw [div_sub_one hy'.ne']
  exact (div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hr hy)

theorem profile_dist (b l : ℝ) (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |profile b l x - profile b l y| ≤ |x-y| / r := by
  have h : LipschitzWith 1 (fun x : ℝ => max l x) := LipschitzWith.id.const_max _
  have hh : |max l x - max l y| ≤ |x-y| := by simpa [Real.dist_eq] using h.dist_le_mul x y
  have h1 := hx.trans (le_max_right l x)
  have h2 := hy.trans (le_max_right l y)
  refine (profile_diff b l x y).trans (le_trans ?_ (div_le_div_of_nonneg_right hh hr.le))
  apply abs_le.mpr
  exact ⟨by rw [neg_le, neg_sub, abs_sub_comm]; exact log_sub_bound hr h2 h1,
    log_sub_bound hr h1 h2⟩

theorem product_diff {g g' h h' : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : 0 ≤ h') :
    |g*h - g'*h'| ≤ |h-h'| + h' * |g-g'| := by
  rw [show g*h - g'*h' = g * (h-h') + h' * (g-g') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg hh]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hg1) _

theorem Ball.defect (B : Ball d) (z : Point d) :
    1 - ‖B.affine z‖^2 =
      (1 - ‖B.center‖^2 - B.radius^2) - 2*B.radius * inner ℝ z B.center +
        B.radius^2 * (1 - ‖z‖^2) := by
  rw [affine, norm_add_sq_real, real_inner_smul_right, real_inner_comm,
    norm_smul, Real.norm_of_nonneg B.pos.le]
  ring

end EuclideanBallJN
