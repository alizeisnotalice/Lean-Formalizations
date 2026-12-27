module

public import EuclideanBallJN.Interior

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real
open Real

namespace EuclideanBallJN

variable {d : ℕ} {Q B : Ball d} {f : Point d → ℝ}

variable {s t w : ℝ} {x y m : Point d} {E : Set (Point d)}

/-- The geometric mean of two heat densities is a constant times another heat density. -/
theorem kernel_overlap (hs : 0 < s) (ht : 0 < t) (x y z : Point d) :
    kernel s x z * kernel t y z =
      (exp (-(‖y-x‖^2)/(s+t)) * (2*√(s*t)/(s+t))^d) *
        kernel (2*(s*t/(s+t))) (x + (s/(s+t)) • (y-x)) z ^ 2 := by
  let u := s*t/(s+t)
  have hu : 0 < u := by unfold u; positivity
  let p := x + (s/(s+t)) • (y-x)
  have ha := complete_sq hs ht (z-x) (y-x)
  rw [sub_sub_sub_cancel_right, sub_sub, norm_sub_rev y z] at ha
  have hd : (2*√(s*t)/(s+t)) * (√(π*s) * √(π*t)) = (√(π*(2*u)))^2 := by
    rw [sq_sqrt (by positivity), ← sqrt_mul (by positivity),
      show π*s*(π*t) = π^2*(s*t) by ring, sqrt_mul (sq_nonneg _), sqrt_sq pi_pos.le]
    unfold u
    field_simp
    linarith [sq_sqrt (show 0 ≤ s*t by positivity)]
  have hh : (2*√(s*t)/(s+t))^d * ((√(π*s))^d * (√(π*t))^d) = ((√(π*(2*u)))^d)^2 := by
    rw [← mul_pow, ← mul_pow, hd, pow_right_comm]
  have hex : exp (-(‖z-p‖^2)/u) = exp (-(‖z-p‖^2)/(2*u))^2 := by
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  change kernel s x z * kernel t y z = _ * kernel (2*u) p z ^ 2
  unfold kernel
  rw [div_mul_div_comm, ← exp_add, ha, exp_add, div_pow _ _ 2, ← hh]
  change (exp _ * exp (-(‖z-p‖^2)/u)) / _ = _
  rw [hex]
  field_simp

theorem overlap_lower (hs : 0 < s) (ht : 0 < t)
    (hc : ‖y-x‖^2 ≤ (s+t)/2) (hr : (1:ℝ)/2 ≤ (2*√(s*t)/(s+t))^d) (z : Point d) :
    kernel (2*(s*t/(s+t))) (x + (s/(s+t)) • (y-x)) z ^ 2 ≤
      4 * (kernel s x z * kernel t y z) := by
  have ha : 1/2 ≤ exp (-(‖y-x‖^2)/(s+t)) := by
    have hh : -1/2 ≤ -(‖y-x‖^2)/(s+t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [add_one_le_exp (-(‖y-x‖^2)/(s+t))]
  rw [kernel_overlap hs ht, ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)

theorem heat_overlap (hs : 0 < s) (ht : 0 < t) (hw : 0 < w)
    (ho : ∀ z, kernel w m z ^ 2 ≤ 4 * (kernel s x z * kernel t y z))
    (he : heat s x E ≤ 1/32) : heat w m E ≤ 3/8 := by
  have hi := ((kernel_integrable hs x).restrict (s := E)).const_mul (4:ℝ)
  have hj := ((kernel_integrable ht y).restrict (s := E)).const_mul (1/4:ℝ)
  refine (integral_mono (kernel_integrable hw m).restrict (hi.add hj) ?_).trans ?_
  · intro z
    simp only [Pi.add_apply]
    have h := ho z
    nlinarith only [h, kernel_pos hs x z, kernel_pos ht y z,
      sq_nonneg (4*kernel s x z - 1/4*kernel t y z)]
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_const_mul]
    change 4*heat s x E + 1/4*heat t y E ≤ _
    linarith [heat_le_one ht y E]

theorem close_medians (hs : 0 < s) (ht : 0 < t) (hm : Measurable f)
    (hc : ‖y-x‖^2 ≤ (s+t)/2) (hr : (1:ℝ)/2 ≤ (2*√(s*t)/(s+t))^d)
    {a b : ℝ} (ha : heat s x {z | 4097 < |f z - a|} ≤ 1/32)
    (hb : heat t y {z | 4097 < |f z - b|} ≤ 1/32) : |a-b| ≤ 8194 := by
  by_contra! hh
  let E := {z | 4097 < |f z - a|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (by fun_prop : Measurable fun z => |f z - a|)
  have hsub : Eᶜ ⊆ {z | 4097 < |f z - b|} := by
    intro z hz
    have h1 : |f z - a| ≤ 4097 := le_of_not_gt hz
    have h2 := abs_sub_le a (f z) b
    rw [abs_sub_comm a (f z)] at h2
    show 4097 < |f z - b|
    linarith
  have hw : 0 < 2*(s*t/(s+t)) := by positivity
  let m := x + (s/(s+t)) • (y-x)
  have ho := overlap_lower hs ht hc hr
  have h1 := heat_overlap hs ht hw ho ha
  have h2 := heat_overlap ht hs hw (m := m) (x := y) (y := x)
    (fun z => by rw [mul_comm (kernel t y z)]; exact ho z) ((heat_mono ht y hsub).trans hb)
  have h3 := heat_compl hw m hE
  exact (by norm_num : ¬ (1:ℝ) ≤ 3/8 + 3/8) (h3 ▸ add_le_add h1 h2)

end EuclideanBallJN
