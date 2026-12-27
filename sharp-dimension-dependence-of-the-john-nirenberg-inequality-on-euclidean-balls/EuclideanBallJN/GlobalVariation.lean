module

public import EuclideanBallJN.Bands

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n δ η : ℝ} {e u z : Point d}

theorem profile_split {r : ℝ} (hr : 0 < r) (hη : 0 < η) (δ x y : ℝ) :
    |profile δ η |x| - profile δ η (max r |y|)| ≤
      profile r η |x| + |x-y|/r := by
  refine (abs_sub_le _ (profile δ η (max r |x|)) _).trans (add_le_add ?_ ?_)
  · refine (profile_diff _ _ _ _).trans ?_
    by_cases ht : r ≤ max η |x|
    · rw [show max η (max r |x|) = max η |x| by
        rw [max_left_comm, max_eq_right ht], sub_self, abs_zero]
      exact profile_nonneg _ _ _
    · have h := le_of_not_ge ht
      rw [show max η (max r |x|) = r by rw [max_left_comm, max_eq_left h],
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
          (log_le_log (lt_max_of_lt_left hη) h))]
      exact le_max_right _ _
  · refine (profile_dist δ η hr (le_max_left _ _) (le_max_left _ _)).trans
      (div_le_div_of_nonneg_right ?_ hr.le)
    have hh : LipschitzWith 1 (fun a : ℝ => max r a) := LipschitzWith.id.const_max _
    have h1 : abs (max r |x| - max r |y|) ≤ abs (|x|-|y|) := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hh.dist_le_mul |x| |y|
    exact h1.trans (abs_abs_sub_abs_le _ _)

theorem wholeGate_dist (B : Ball d) (e z : Point d) (hn : 0 < n) (hδ : 0 < δ) (c : ℝ) :
    |wholeGate e n δ c (B.affine z) - wholeGate e n δ c B.center| ≤
      (n*B.radius * |inner ℝ z e|) / δ := by
  unfold wholeGate
  refine (ramp_dist _ _).trans ?_
  rw [show ∀ x y : ℝ, 2-x/δ-(2-y/δ) = (y-x)/δ from fun x y => by ring,
    abs_div, abs_of_pos hδ, abs_sub_comm]
  apply div_le_div_of_nonneg_right _ hδ.le
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [coord, coord, Ball.affine, inner_add_left, real_inner_smul_left,
    show n * (inner ℝ B.center e + B.radius * inner ℝ z e) - c -
    (n * inner ℝ B.center e - c) = n*B.radius * inner ℝ z e by ring,
    abs_mul, abs_of_pos (mul_pos hn B.pos)]

def radialCenter (B : Ball d) (n : ℝ) := n * (‖B.center‖^2 + B.radius^2 - 1)

theorem radial_diff (hn : 0 < n) (hr : B.radius ≤ 1/8) (hb : ‖B.center‖ ≤ 2)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) :
    |radial n (B.affine z) - radialCenter B n| / B.radius ≤
      n * (4 * |inner ℝ z u| + (1 - ‖z‖^2)) := by
  have h0 := B.pos
  have hd : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have ha : |inner ℝ z B.center| ≤ 2 * |inner ℝ z u| := by
    conv_lhs => rw [hu, real_inner_smul_right, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have heq : radial n (B.affine z) - radialCenter B n =
      B.radius * (n * (2*inner ℝ z B.center - B.radius*(1-‖z‖^2))) := by
    unfold radial radialCenter
    linarith only [congrArg (fun a : ℝ => n * a) (B.defect z)]
  rw [heq, abs_mul, abs_of_pos h0, mul_div_cancel_left₀ _ h0.ne', abs_mul, abs_of_pos hn]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hn.le
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (mul_nonneg h0.le hd)]
  nlinarith

def wholeConstant (B : Ball d) (e : Point d) (n δ η c : ℝ) :=
  wholeGate e n δ c B.center * profile δ η (max B.radius |radialCenter B n|)

theorem whole_small (h : WholeParam d n δ η) (e : Point d) (c : ℝ)
    (hr : B.radius ≤ 1/8) (hb : ‖B.center‖ ≤ 2)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) :
    |wholeExample e n δ η c (B.affine z) - wholeConstant B e n δ η c| ≤
      profile B.radius η |radial n (B.affine z)| +
        n * (4 * |inner ℝ z u| + (1 - ‖z‖^2) + |inner ℝ z e|) := by
  have hn := h.pos
  have hδ := h.width
  have hp := profile_split B.pos h.cutoff δ (radial n (B.affine z)) (radialCenter B n)
  have hd := radial_diff hn hr hb hu hz
  have hc := profile_mul (l := η) hδ B.pos (le_max_left B.radius |radialCenter B n|)
  unfold wholeExample wholeConstant
  refine (product_diff (ramp_nonneg _) (ramp_le _) (profile_nonneg _ _ _)).trans ?_
  rw [mul_add n (_ + _), ← add_assoc]
  refine add_le_add (hp.trans (add_le_add_right hd _))
    ((mul_le_mul_of_nonneg_left (wholeGate_dist B e z hn hδ c) (profile_nonneg _ _ _)).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ hδ]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hn.le (abs_nonneg (inner ℝ z e)))]

theorem near_center (h : WholeParam d n δ η) (hr : B.radius ≤ 1/8)
    (e : Point d) (c : ℝ) {x : Point d} (hx : x ∈ B.region)
    (hf : wholeExample e n δ η c x ≠ 0) : 1/2 ≤ ‖B.center‖ ∧ ‖B.center‖ ≤ 2 := by
  have h1 : |radial n x| < δ := by
    by_contra! h1
    exact hf (by rw [wholeExample, profile_zero h.width h1, mul_zero])
  rw [radial, abs_mul, abs_of_pos h.pos] at h1
  have h2 := (mul_le_mul_of_nonneg_right h.large (abs_nonneg _)).trans
    (h1.le.trans h.width_le)
  have h3 := abs_le.mp (show |‖x‖^2 - 1| ≤ 1/8 by linarith)
  have h4 := abs_le.mp ((abs_norm_sub_norm_le x B.center).trans
    ((show ‖x - B.center‖ < B.radius by rw [← dist_eq_norm]; exact hx).le.trans hr))
  have h5 : 3/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 := by constructor <;> nlinarith [norm_nonneg x]
  constructor <;> linarith

end EuclideanBallJN
