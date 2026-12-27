module

public import EuclideanBallJN.Affine
public import EuclideanBallJN.Truncate
public import EuclideanBallJN.Prefactor

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem mem_unit {x : Point d} : x ∈ (unitBall d).region ↔ ‖x‖ < 1 := by
  simp [unitBall, Ball.region, Metric.mem_ball]

theorem Ball.mass_eq (B : Ball d) : B.mass = B.radius^d * (unitBall d).mass := by
  have h := B.mass_push (unitBall d)
  rw [Ball.push_unit] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ B.pos.ne'), one_mul]

theorem Ball.prob_le_radius {E : Set (Point d)} (B : Ball d)
    (h : (unitBall d).region ∩ E ⊆ B.region) :
    (unitBall d).prob E ≤ B.radius^d := by
  rw [Ball.prob, div_le_iff₀ (unitBall d).mass_pos, ← B.mass_eq]
  exact measureReal_mono h B.vfinite.ne

theorem direction [NeZero d] (a : Point d) :
    ∃ e : Point d, ‖e‖ = 1 ∧ a = ‖a‖ • e := by
  by_cases ha : a = 0
  · obtain ⟨e, he⟩ := exists_norm_eq (Point d) zero_le_one
    exact ⟨e, he, by simp [ha]⟩
  · have h := norm_pos_iff.mpr ha
    refine ⟨‖a‖⁻¹ • a, ?_, (smul_inv_smul₀ h.ne' _).symm⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

theorem Ball.sub_unit [NeZero d] (B : Ball d) :
    B.region ⊆ (unitBall d).region ↔ B.radius + ‖B.center‖ ≤ 1 := by
  constructor
  · intro hs
    obtain ⟨e, he, ha⟩ := direction B.center
    have hc : ‖B.center‖ < 1 := mem_unit.mp (hs (mem_ball_self B.pos))
    by_contra! h
    let t : ℝ := 1 - ‖B.center‖
    have ht : 0 < t := sub_pos.mpr hc
    have hu : B.center + t • e ∈ B.region := by
      change dist (B.center + t • e) B.center < B.radius
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, he, mul_one]
      dsimp [t]
      linarith
    have hv := mem_unit.mp (hs hu)
    conv_lhs at hv => arg 1; lhs; rw [ha]
    rw [← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), he] at hv
    dsimp [t] at hv
    linarith
  · intro h
    apply Metric.ball_subset_ball'
    simpa [unitBall] using h

/-- The cap fits in a translated ball of radius exp(-t²/2).
This avoids the need for a coordinate density formula for the upper tail. -/
theorem cap_upper {e : Point d} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (unitBall d).prob {x | t ≤ inner ℝ x e} ≤ exp ((d:ℝ) * (-(t^2)/2)) := by
  rw [Real.exp_nat_mul]
  let R := exp (-(t^2)/2)
  let B : Ball d := ⟨t • e, R, Real.exp_pos _⟩
  apply B.prob_le_radius
  intro x hx
  have hu := mem_unit.mp hx.1
  have ha : t ≤ inner ℝ x e := hx.2
  change dist x (t • e) < R
  rw [dist_eq_norm]
  have hR : R^2 = exp (-(t^2)) := by
    unfold R
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h₂ : ‖x - t • e‖^2 < R^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht, hR]
    have h₁ : ‖x‖^2 < 1 := by nlinarith [norm_nonneg x]
    have h₃ : (t * ‖e‖)^2 ≤ t^2 := by
      have h4 : t * ‖e‖ ≤ t := mul_le_of_le_one_right ht he
      nlinarith [mul_nonneg ht (norm_nonneg e)]
    nlinarith [Real.add_one_le_exp (-(t^2)), mul_le_mul_of_nonneg_left ha ht]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le h₂

theorem cap_abs {e : Point d} (he : ‖e‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (unitBall d).prob {x | t ≤ |inner ℝ x e|} ≤ 2 * exp ((d:ℝ) * (-(t^2)/2)) := by
  let U := unitBall d
  refine le_trans (U.prob_mono (F := {x | t ≤ inner ℝ x e} ∪ {x | t ≤ inner ℝ x (-e)}) ?_)
    ((U.prob_union _ _).trans ?_)
  · intro x hx
    change t ≤ |inner ℝ x e| at hx
    change t ≤ inner ℝ x e ∨ t ≤ inner ℝ x (-e)
    rw [inner_neg_right]
    exact le_abs.mp hx
  · rw [two_mul]
    exact add_le_add (cap_upper he ht) (cap_upper (by rw [norm_neg]; exact he) ht)

theorem radial_tail (d : ℕ) (t : ℝ) :
    (unitBall d).prob {x | t ≤ 1 - ‖x‖^2} ≤ exp ((d:ℝ) * (-t/2)) := by
  rw [Real.exp_nat_mul]
  let B : Ball d := ⟨0, exp (-t/2), Real.exp_pos _⟩
  by_cases ht : 0 < t
  · apply B.prob_le_radius
    intro x hx
    change dist x 0 < exp (-t/2)
    rw [dist_zero_right]
    apply lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le
    have h₀ : t ≤ 1 - ‖x‖^2 := hx.2
    rw [sq (exp _), ← Real.exp_add, show -t/2 + -t/2 = -t by ring]
    linarith [Real.add_one_lt_exp (show -t ≠ 0 by linarith)]
  · exact ((unitBall d).prob_le_one _).trans (one_le_pow₀ (Real.one_le_exp_iff.mpr (by linarith)))

end EuclideanBallJN
