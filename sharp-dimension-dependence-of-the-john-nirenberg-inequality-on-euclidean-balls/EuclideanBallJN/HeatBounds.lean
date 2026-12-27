module

public import EuclideanBallJN.Heat

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

theorem heat_cont (hE : volume E ≠ ∞) {p : ℝ × Point d} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × Point d => heat q.1 q.2 E) p := by
  have hp' := half_pos hp
  have h0 : ∀ᶠ q : ℝ × Point d in 𝓝 p, p.1/2 < q.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (half_lt_self hp))
  apply continuousAt_of_dominated (F := fun q : ℝ × Point d => kernel q.1 q.2)
    (bound := fun _ => 1 / (√(π*(p.1/2)))^d)
  · exact h0.mono fun q hq => (kernel_cont (hp'.trans hq) _).aestronglyMeasurable
  · filter_upwards [h0] with q hq
    have h := hp'.trans hq
    refine Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (kernel_pos h _ _).le]
    refine (kernel_bound h _ _).trans ?_
    gcongr
  · exact integrableOn_const hE
  · refine Eventually.of_forall fun a => ?_
    have h : (√(π*p.1))^d ≠ 0 := by positivity
    have := hp.ne'
    unfold kernel
    fun_prop

theorem kernel_ratio (ht : 0 < t) (hT : t ≤ T) (x y z : Point d) :
    kernel t x y = exp ((d:ℝ)/2 * log (T/t) + (-(‖y-x‖^2)/t + ‖y-z‖^2/T)) *
      kernel T z y := by
  have ht' := ht.trans_le hT
  have h : exp ((d:ℝ)/2 * log (T/t)) = (√(π*T))^d / (√(π*t))^d := by
    rw [show (d:ℝ)/2 * log (T/t) = d * (log (T/t)/2) by ring, exp_nat_mul,
      ← log_sqrt (by positivity), exp_log (by positivity), ← div_pow, ← sqrt_div (by positivity),
      show π*T/(π*t) = T/t by field_simp]
  rw [exp_add, h, kernel, kernel, mul_assoc, ← mul_div_assoc, ← exp_add,
    show -(‖y-x‖^2)/t + ‖y-z‖^2/T + -(‖y-z‖^2)/T = -(‖y-x‖^2)/t by ring]
  field_simp

theorem heat_outside (ht : 0 < t) (x : Point d) (hr : 0 < r) :
    heat t x (ball x r)ᶜ ≤ exp (d - r^2/(2*t)) := by
  let C := exp (d - r^2/(2*t))
  have ht' : 0 < 2*t := by positivity
  have hK (y : Point d) (hy : y ∈ (ball x r)ᶜ) : kernel t x y ≤ C * kernel (2*t) x y := by
    have hy' : r ≤ ‖y-x‖ := by simpa [mem_ball, dist_eq_norm] using hy
    rw [kernel_ratio ht (show t ≤ 2*t by linarith) x y x]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (kernel_pos ht' _ _).le
    rw [mul_div_cancel_right₀ _ ht.ne',
      show -(‖y-x‖^2)/t + ‖y-x‖^2/(2*t) = -(‖y-x‖^2)/(2*t) by ring]
    rw [sub_eq_add_neg (d:ℝ), ← neg_div]
    apply add_le_add
    · nlinarith [log_le_self (by norm_num : (0:ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) d]
    · exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hr.le hy' _)) ht'.le
  have h0 : 0 < C := exp_pos _
  refine (setIntegral_mono_on (kernel_integrable ht _).integrableOn
    ((kernel_integrable ht' _).const_mul C).integrableOn measurableSet_ball.compl hK).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right h0.le (heat_le_one ht' _ _)

theorem outside_small (d : ℕ) (hr : 0 < r) {a : ℝ} (ha : 0 < a) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, 0 < t → t ≤ τ → ∀ x : Point d,
      heat t x (ball x r)ᶜ ≤ a*t := by
  let b := r^2/4
  have hb : 0 < b := by unfold b; positivity
  refine ⟨a*b^2/exp d, by positivity, ?_⟩
  intro t ht h x
  refine (heat_outside ht x hr).trans ?_
  rw [show r^2/(2*t) = 2*(b/t) by unfold b; ring, exp_sub, two_mul, exp_add, ← sq]
  have hi : b/t ≤ exp (b/t) := by linarith [add_one_le_exp (b/t)]
  refine (div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (by positivity) hi 2)).trans ?_
  rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos _)).mp h) ht.le]

theorem kernel_exit (hd : 16 ≤ d) (ht : 0 < t) (hT : t ≤ T) (hscale : d*T ≤ Q.radius^2/1024)
    (hx : Q.radius/2 ≤ dist x Q.center) (hy : dist y Q.center ≤ Q.radius/8) :
    kernel t x y ≤ (1/2) * kernel T Q.center y := by
  have ht' := ht.trans_le hT
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hr := Q.pos
  have hu : 3*Q.radius/8 ≤ ‖y-x‖ := by
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle x y Q.center]
  rw [dist_eq_norm] at hy
  rw [kernel_ratio ht hT x y Q.center]
  refine mul_le_mul_of_nonneg_right (le_trans (exp_le_exp.mpr (show _ ≤ (-1:ℝ) from ?_)) ?_)
    (kernel_pos ht' _ _).le
  · have hl := mul_le_mul_of_nonneg_left (log_le_self (div_pos ht' ht).le)
      (show 0 ≤ (d:ℝ)/2 by positivity)
    have hv := div_le_div_of_nonneg_left (sq_nonneg ‖y-Q.center‖) ht hT
    refine (add_le_add hl (add_le_add_right hv _)).trans ?_
    rw [← mul_div_assoc, ← add_div, ← add_div, div_le_iff₀ ht]
    nlinarith [norm_nonneg (y-Q.center), mul_le_mul_of_nonneg_right hd' ht'.le]
  · rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

end EuclideanBallJN
