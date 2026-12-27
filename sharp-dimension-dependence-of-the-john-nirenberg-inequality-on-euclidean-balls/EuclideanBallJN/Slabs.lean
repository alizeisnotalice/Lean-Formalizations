module

public import EuclideanBallJN.Packing

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

variable {n u : ℝ} {e : Point d}

def coord (n : ℝ) (e x : Point d) := n * inner ℝ x e

def radial (n : ℝ) (x : Point d) := n * (‖x‖^2 - 1)

theorem Ball.affine_step (B : Ball d) (x e : Point d) (a : ℝ) :
    B.affine (x + a • e) = B.affine x + (B.radius*a) • e := by
  simp only [affine, smul_add, smul_smul, add_assoc]

theorem coord_slab (B : Ball d) (hn : 0 < n) (hn2 : n^2 = d) (he : ‖e‖ = 1)
    (c : ℝ) (hu : 0 < u) :
    B.prob {x | |coord n e x - c| < u} ≤ 8 * u / B.radius := by
  have hr := B.pos
  rw [← B.prob_from_unit]
  let w := (2*u)/(n*B.radius)
  change (unitBall d).prob {z | |coord n e (B.affine z) - c| < u} ≤ _
  have hw : 0 < w := by unfold w; positivity
  refine (slab_prob hn hn2 he hw (measurableSet_lt (by unfold coord Ball.affine; fun_prop)
    measurable_const) ?_).trans (le_of_eq (by unfold w; field_simp; ring))
  intro z hz a ha hy
  have h1 : |coord n e (B.affine z) - c| < u := hz.2
  have h2 : |coord n e (B.affine (z + a • e)) - c| < u := hy.2
  rw [B.affine_step, coord, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at h2
  unfold coord at h1
  linarith only [(div_le_iff₀ (mul_pos hn hr)).mp ha, (abs_lt.mp h1).1, (abs_lt.mp h2).2]

theorem radial_step (B : Ball d) (hn : 0 < n) (he : ‖e‖ = 1)
    (ha : B.center = ‖B.center‖ • e) (hlo : 1/2 ≤ ‖B.center‖) (hr : B.radius ≤ 1/8)
    {z : Point d} (hz : ‖z‖ < 1) {a : ℝ} (hp : 0 < a) :
    a * (n*B.radius) / 2 ≤ radial n (B.affine (z + a • e)) - radial n (B.affine z) := by
  have hr' := B.pos
  have hi : -1 ≤ inner ℝ z e := by
    have hu := abs_real_inner_le_norm z e
    rw [he, mul_one] at hu
    linarith [(abs_le.mp hu).1]
  have hx : 1/4 ≤ inner ℝ (B.affine z) e := by
    rw [Ball.affine, inner_add_left, real_inner_smul_left]
    have h : inner ℝ B.center e = ‖B.center‖ := by
      conv_lhs => rw [ha, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      ring
    rw [h]
    nlinarith
  rw [B.affine_step, radial, radial, norm_add_sq_real, norm_smul, Real.norm_of_nonneg
    (mul_pos hr' hp).le, he, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left hx (mul_pos hn (mul_pos hr' hp)).le
  nlinarith only [h1, mul_nonneg hn.le (sq_nonneg (B.radius*a))]

theorem radial_slab [NeZero d] (hn : 0 < n) (hn2 : n^2 = d)
    (hlo : 1/2 ≤ ‖B.center‖) (hr : B.radius ≤ 1/8) (hu : 0 < u) :
    B.prob {x | |radial n x| < u} ≤ 16 * u / B.radius := by
  obtain ⟨e,he,ha⟩ := direction B.center
  have hr' := B.pos
  rw [← B.prob_from_unit]
  let w := (4*u)/(n*B.radius)
  change (unitBall d).prob {z | |radial n (B.affine z)| < u} ≤ _
  have hw : 0 < w := by unfold w; positivity
  refine (slab_prob hn hn2 he hw (measurableSet_lt (by unfold radial Ball.affine; fun_prop)
    measurable_const) ?_).trans (le_of_eq (by unfold w; field_simp; ring))
  intro z hz a ha' hy
  have h1 : |radial n (B.affine z)| < u := hz.2
  have h2 : |radial n (B.affine (z + a • e))| < u := hy.2
  have h3 := radial_step B hn he ha hlo hr (mem_unit.mp hz.1) (hw.trans_le ha')
  linarith only [(div_le_iff₀ (mul_pos hn hr')).mp ha', (abs_lt.mp h1).1, (abs_lt.mp h2).2, h3]

theorem exp_quartic {x : ℝ} (hx : 0 ≤ x) : 1 + (x^2)^2 ≤ 257 * exp x := by
  have h : x/4 ≤ exp (x/4) := by linarith [add_one_le_exp (x/4)]
  have h4 := pow_le_pow_left₀ (by positivity) h 4
  rw [← exp_nat_mul, show ((4:ℕ):ℝ) * (x/4) = x by norm_num; ring] at h4
  linarith [one_le_exp_iff.mpr hx]

theorem log_profile_tail [NeZero d] (hn : 0 < n) (hn2 : n^2 = d)
    (hlo : 1/2 ≤ ‖B.center‖) (hr : B.radius ≤ 1/8) {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : 0 < t) :
    B.prob {x | t < (profile B.radius η |radial n x|)^2} ≤
      4112 * (1+t^2)⁻¹ := by
  have hr' := B.pos
  have hx := sqrt_nonneg t
  have hu : 0 < B.radius / exp (√t) := by positivity
  refine (B.prob_mono ?_).trans ((radial_slab hn hn2 hlo hr hu).trans ?_)
  · intro x h
    have h1 : √t < profile B.radius η |radial n x| := by
      have h0 := profile_nonneg B.radius η |radial n x|
      have h' : t < (profile B.radius η |radial n x|)^2 := h
      exact (sqrt_lt' (by nlinarith : 0 < profile B.radius η |radial n x|)).mpr h'
    have h2 := (lt_max_iff.mp h1).resolve_left (not_lt.mpr hx)
    have h3 : 0 < max η |radial n x| := lt_max_of_lt_left hη
    rw [← log_div hr'.ne' h3.ne'] at h2
    have h4 := exp_lt_exp.mpr h2
    rw [exp_log (div_pos hr' h3), lt_div_iff₀ h3, mul_comm] at h4
    exact lt_of_le_of_lt (le_max_right _ _) ((lt_div_iff₀ (exp_pos _)).mpr h4)
  · have h := exp_quartic hx
    rw [sq_sqrt ht.le] at h
    rw [show 16 * (B.radius / exp √t) / B.radius = 16 / exp √t by field_simp,
      ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith

theorem log_profile_sq_mean [NeZero d] (hn : 0 < n) (hn2 : n^2 = d)
    (hlo : 1/2 ≤ ‖B.center‖) (hr : B.radius ≤ 1/8) {η : ℝ} (hη : 0 < η) :
    mean B (fun x => (profile B.radius η |radial n x|)^2) ≤ 8224 := by
  have hc : Continuous (fun x : Point d => (profile B.radius η |radial n x|)^2) :=
    ((profile_cont _ hη).comp (by unfold radial; fun_prop)).pow 2
  rw [← B.law_integral, (B.integrable_law hc).integral_eq_integral_meas_lt
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
    (integrable_inv_one_add_sq.integrableOn.integrable.const_mul (4112:ℝ)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [B.law_real]
    exact log_profile_tail hn hn2 hlo hr hη ht
  · rw [integral_const_mul, integral_Ioi_inv_one_add_sq, arctan_zero]
    linarith [pi_le_four]

end EuclideanBallJN
