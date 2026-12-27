module

public import EuclideanBallJN.LocalData

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n t : ℝ} {e u z : Point d}

theorem parentGate_dist (B : Ball d) (e z : Point d) (hn : 0 < n) (t : ℝ) :
    |parentGate e n t (B.affine z) - parentGate e n t B.center| ≤
      n*B.radius * |inner ℝ z e| := by
  unfold parentGate
  refine (ramp_dist _ _).trans ?_
  rw [Ball.affine, inner_add_left, real_inner_smul_left,
    show n * (inner ℝ B.center e + B.radius * inner ℝ z e - 2*t) -
      n * (inner ℝ B.center e - 2*t) = n*B.radius * inner ℝ z e by ring,
    abs_mul, abs_of_pos (mul_pos hn B.pos)]

def middle (B : Ball d) := 1 - ‖B.center‖^2 - B.radius^2

theorem middle_ge (hb : B.radius + ‖B.center‖ ≤ 1) :
    2 * B.radius * (1-B.radius) ≤ middle B := by
  unfold middle
  nlinarith [norm_nonneg B.center]

theorem defect_small (hb : B.radius + ‖B.center‖ ≤ 1) (hr : B.radius ≤ 1/2)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) (hg : |inner ℝ z u| ≤ 1/8) :
    B.radius ≤ middle B ∧ B.radius/2 ≤ 1 - ‖B.affine z‖^2 ∧
      |(1 - ‖B.affine z‖^2) - middle B| ≤ B.radius * (2 * |inner ℝ z u| + (1-‖z‖^2)) := by
  have h0 := B.pos
  have h1 : B.radius ≤ middle B := by nlinarith [middle_ge hb]
  have h2 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have h3 : |inner ℝ z B.center| ≤ |inner ℝ z u| := by
    conv_lhs => rw [hu, real_inner_smul_right, abs_mul, abs_norm]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h4 := (le_abs_self _).trans (h3.trans hg)
  rw [B.defect]
  change _ ∧ _ ≤ middle B - _ + _ ∧ |middle B - _ + _ - middle B| ≤ _
  refine ⟨h1, ?_, ?_⟩
  · nlinarith only [h0, h1, mul_le_mul_of_nonneg_left h4 h0.le, mul_nonneg (sq_nonneg B.radius) h2]
  · obtain ⟨hL,hU⟩ := abs_le.mp h3
    have h5 : B.radius^2 * (1-‖z‖^2) ≤ B.radius * (1-‖z‖^2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hU h0.le, mul_nonneg (sq_nonneg B.radius) h2, h5]
    · nlinarith only [mul_le_mul_of_nonneg_left hL h0.le, h5]

theorem defect_large (hb : B.radius + ‖B.center‖ ≤ 1) (hr : 1/2 ≤ B.radius)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) (hg : |inner ℝ z u| ≤ 1/8) :
    ‖B.center‖/2 ≤ 1 - ‖B.affine z‖^2 := by
  have h0 := B.pos
  have h1 : ‖B.center‖ ≤ middle B := by
    nlinarith only [hb, middle_ge hb, hr, norm_nonneg B.center]
  have h2 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have h3 : inner ℝ z B.center ≤ ‖B.center‖/8 := by
    conv_lhs => rw [hu, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hg) (norm_nonneg B.center)]
  rw [B.defect]
  change _ ≤ middle B - _ + _
  have h4 : B.radius*‖B.center‖ ≤ ‖B.center‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith [norm_nonneg B.center])
  nlinarith only [h1, h4, mul_le_mul_of_nonneg_left h3 h0.le,
    mul_nonneg (sq_nonneg B.radius) h2, norm_nonneg B.center]

def parentConstant (B : Ball d) (e : Point d) (n t : ℝ) :=
  if B.radius ≤ 1/2 then n * (parentGate e n t B.center * profile 1 (1/n) (n*middle B))
  else 0

theorem parent_large (h : ParentParam d n t) (he : ‖e‖ ≤ 1)
    (hb : B.radius + ‖B.center‖ ≤ 1) (hr : 1/2 ≤ B.radius)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) (hg : |inner ℝ z u| ≤ t)
    (hf : |inner ℝ z e| ≤ t) : parentExample e n t (B.affine z) = 0 := by
  have hn := h.pos
  unfold parentExample
  by_cases hx : 1 ≤ n * (1 - ‖B.affine z‖^2)
  · rw [profile_zero one_pos hx, mul_zero, mul_zero]
  have hD := defect_large hb hr hu hz (hg.trans h.lt)
  have hC : ‖B.center‖ ≤ t := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [h.gt, mul_le_mul_of_nonneg_left hD hn.le, hx]
  have hE : inner ℝ B.center e ≤ t :=
    (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans hC)
  have hZ : B.radius * inner ℝ z e ≤ t :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf) B.pos.le).trans
      (mul_le_of_le_one_left h.tpos.le (by linarith [norm_nonneg B.center]))
  have hG : parentGate e n t (B.affine z) = 0 := by
    rw [parentGate, Ball.affine, inner_add_left, real_inner_smul_left]
    exact ramp_zero (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
  rw [hG, zero_mul, mul_zero]

theorem parent_small (h : ParentParam d n t) (e : Point d)
    (hb : B.radius + ‖B.center‖ ≤ 1) (hr : B.radius ≤ 1/2)
    (hu : B.center = ‖B.center‖ • u) (hz : ‖z‖ < 1) (hg : |inner ℝ z u| ≤ t) :
    |parentExample e n t (B.affine z) - parentConstant B e n t| ≤
      n * (2 * (2 * |inner ℝ z u| + (1 - ‖z‖^2)) + |inner ℝ z e|) := by
  obtain ⟨hm,hd,hb'⟩ := defect_small hb hr hu hz (hg.trans h.lt)
  have hn := h.pos
  have hr' := B.pos
  have h0 := mul_pos hn hr'
  have hp := profile_dist 1 (1/n) (mul_pos hn (half_pos hr'))
    (mul_le_mul_of_nonneg_left hd hn.le)
    (mul_le_mul_of_nonneg_left ((half_le_self hr'.le).trans hm) hn.le)
  have hc := profile_mul (l := 1/n) one_pos h0 (mul_le_mul_of_nonneg_left hm hn.le)
  rw [parentConstant, ite_eq_left hr, parentExample, ← mul_sub, abs_mul, abs_of_pos hn]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine (product_diff (ramp_nonneg _) (ramp_le _) (profile_nonneg _ _ _)).trans
    (add_le_add (hp.trans ?_) ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos hn, div_le_iff₀ (mul_pos hn (half_pos hr'))]
    nlinarith only [mul_le_mul_of_nonneg_left hb' hn.le]
  · refine (mul_le_mul_of_nonneg_left (parentGate_dist B e z hn t) (profile_nonneg _ _ _)).trans ?_
    rw [← mul_assoc, mul_comm (profile _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hc

end EuclideanBallJN
