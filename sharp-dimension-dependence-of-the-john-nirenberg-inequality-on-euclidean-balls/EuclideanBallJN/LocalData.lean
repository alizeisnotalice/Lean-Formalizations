module

public import EuclideanBallJN.Shell

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

/-- Here n = √d. The coordinate gate starts at 2t, and is one by 3t. -/
structure ParentParam (d : ℕ) (n t : ℝ) : Prop where
  dim : 16 ≤ d
  large : 128 ≤ n
  root : n^2 = d
  lt : t ≤ 1/8
  gt : 2 ≤ n*t
  square : (d:ℝ)*t^2 = 8*log d

variable {n t : ℝ}

theorem parent_params (hd : 1048576 ≤ d) :
    ∃ n t, ParentParam d n t := by
  let n := √(d:ℝ)
  have hD : (1048576:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hn : 1024 ≤ n := by
    apply Real.le_sqrt (by norm_num) hd0.le |>.mpr
    norm_num
    exact hd
  have hn0 : 0 < n := by linarith
  have hs : n^2 = d := sq_sqrt hd0.le
  have hl := log_dim (show 16 ≤ d by omega)
  have h0 : 0 < 8*log d := by linarith
  have hlog : log (d:ℝ) ≤ 2*n := by
    rw [← hs, log_pow]
    norm_num
    linarith [log_le_self hn0.le]
  refine ⟨n, √(8*log d) / n, ?_⟩
  constructor
  · omega
  · linarith
  · exact hs
  · rw [div_le_iff₀ hn0]
    apply (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith
  · rw [mul_div_cancel₀ _ hn0.ne']
    exact (le_sqrt (by norm_num) h0.le).mpr (by linarith)
  · rw [div_pow, sq_sqrt h0.le, hs, mul_div_cancel₀ _ hd0.ne']

namespace ParentParam

theorem pos (h : ParentParam d n t) : 0 < n := by linarith [h.large]
theorem tpos (h : ParentParam d n t) : 0 < t :=
  pos_of_mul_pos_right (by linarith [h.gt] : 0 < n*t) h.pos.le

theorem log_eq (h : ParentParam d n t) : log (d:ℝ) = 2 * log n := by
  rw [← h.root, log_pow]
  norm_num

theorem log_ge (h : ParentParam d n t) : 1 ≤ log n := by linarith [h.log_eq, log_dim h.dim]

theorem width (h : ParentParam d n t) : 1/n ≤ 1 :=
  (div_le_one h.pos).mpr (by linarith [h.large])

theorem small_cap (h : ParentParam d n t) {e : Point d} (he : ‖e‖ ≤ 1) :
    (unitBall d).prob {z | t ≤ |inner ℝ z e|} ≤ 2 / (d:ℝ)^4 := by
  have hd0 : 0 < (d:ℝ) := by rw [← h.root]; exact pow_pos h.pos _
  refine (cap_abs he h.tpos.le).trans ?_
  rw [show (d:ℝ) * (-(t^2)/2) = -(4 * log d) by linarith [h.square], exp_neg,
    show (4:ℝ) * log d = log ((d:ℝ)^4) by rw [log_pow]; norm_num,
    exp_log (by positivity), div_eq_mul_inv]

theorem mass (h : ParentParam d n t) {e : Point d} (he : ‖e‖ = 1) :
    exp (-(257 * log d)) ≤ (unitBall d).prob (shellCap e (3*t)) := by
  have : NeZero d := ⟨by have := h.dim; omega⟩
  have hd : (16:ℝ) ≤ d := by exact_mod_cast h.dim
  have hd0 : 0 < (d:ℝ) := by linarith
  have hc := h.small_cap he.le
  have hx : (2:ℝ) / (d:ℝ)^4 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) hd 4]
  have hm := cap_lower he h.tpos h.lt (hc.trans hx)
  have ht := h.tpos
  refine le_trans ?_ (shell_cap_prob e (show 0 ≤ 3*t by positivity))
  refine le_trans ?_ (div_le_div_of_nonneg_right hm (by norm_num))
  rw [show -(257 * log d) = (d:ℝ) * (-32*t^2) + -log d by linarith [h.square],
    exp_add, exp_neg, exp_log hd0, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← one_div, div_le_iff₀ hd0]; linarith) (exp_pos _).le

end ParentParam

def parentGate (e : Point d) (n t : ℝ) (x : Point d) :=
  ramp (n * (inner ℝ x e - 2*t))

def parentExample (e : Point d) (n t : ℝ) (x : Point d) :=
  n * (parentGate e n t x * profile 1 (1/n) (n * (1 - ‖x‖^2)))

theorem parent_cont (h : ParentParam d n t) (e : Point d) :
    Continuous (parentExample e n t) := by
  have hn := h.pos
  unfold parentExample parentGate
  exact continuous_const.mul ((ramp_lip.continuous.comp (by fun_prop)).mul
    ((profile_cont 1 (one_div_pos.mpr hn)).comp (by fun_prop)))

theorem parent_range (h : ParentParam d n t) (e x : Point d) :
    0 ≤ parentExample e n t x ∧ parentExample e n t x ≤ n * log n := by
  have hn := h.pos
  have hh := profile_bound (one_div_pos.mpr hn) h.width (n * (1 - ‖x‖^2))
  rw [log_one, show log (1/n) = -log n by rw [one_div, log_inv], sub_neg_eq_add, zero_add] at hh
  refine ⟨mul_nonneg hn.le (mul_nonneg (ramp_nonneg _) (profile_nonneg _ _ _)),
    mul_le_mul_of_nonneg_left ?_ hn.le⟩
  exact (mul_le_of_le_one_left (profile_nonneg _ _ _) (ramp_le _)).trans hh

theorem parent_top (h : ParentParam d n t) (e x : Point d)
    (hx : x ∈ shellCap e (3*t)) : parentExample e n t x = n * log n := by
  have hn := h.pos
  have hu : 1 ≤ n * (inner ℝ x e - 2*t) := by
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hn.le, h.gt]
  have hv : n * (1 - ‖x‖^2) ≤ 1/n := by
    refine (mul_le_mul_of_nonneg_left hx.2 hn.le).trans ?_
    rw [← h.root]
    exact le_of_eq (by field_simp)
  rw [parentExample, parentGate, ramp_one hu, profile_top (one_div_pos.mpr hn) h.width hv,
    log_one, one_div, log_inv, sub_neg_eq_add, zero_add, one_mul]

end EuclideanBallJN
