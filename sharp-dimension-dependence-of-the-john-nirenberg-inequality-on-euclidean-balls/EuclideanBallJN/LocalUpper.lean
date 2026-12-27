module

public import EuclideanBallJN.Averaging
public import EuclideanBallJN.GlobalUpper
public import EuclideanBallJN.LocalLower

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real
open Real

namespace EuclideanBallJN

variable {d : ℕ} {Q B : Ball d} {f : Point d → ℝ}

variable {a t v : ℝ}

theorem path_tail (hd : 16 ≤ d) (hf : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ z, |f z| ≤ M) (ha : NearMedian (heatTime d 1) 0 f a)
    (j : ℕ) (hr : 2 * shrink d ^ j < 1) (u : ℝ) :
    (unitBall d).prob {z | 8194*j + u < |f z - a|} ≤
      2 * (8 * exp (-u/1024)) + 2*d*shrink d ^ j := by
  let r := shrink d ^ j
  have hr0 : 0 < r := pow_pos (shrink_pos hd) _
  have hr1 : 0 < 1-r := by change 2*r < 1 at hr; linarith
  refine local_average hd hr0 hr (measurableSet_lt measurable_const
    (by fun_prop : Measurable fun z => |f z - a|)) (by positivity) ?_
  intro x hx
  let v := (1-r)⁻¹ • x
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = (1-r)⁻¹ • x by rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hr1, mul_one]
    exact hx.le
  obtain ⟨b,hb0,hb1⟩ := median_chain hd hf hm hb ha hv j
  have hp : place v (shrink d ^ j) = x := smul_inv_smul₀ hr1.ne' x
  rw [hp] at hb0
  have ho := unit_sub_osc hd hf hr0 hx.le
  have ht := heatTime_pos hd hr0
  have he := core_tail hd ho hm ht (heatTime_scale hd r).le hb0 u
  refine (heat_mono ht x ?_).trans he
  intro y hy
  have hy' : 8194*j + u < |f y - a| := hy.2
  refine ⟨hy.1, show u < |f y - b| from ?_⟩
  rw [abs_sub_comm a b] at hb1
  linarith only [abs_sub_le (f y) b a, hy', hb1]

/-- A geometric chain of at most 65 √d v steps reaches depth exp(-v). -/
theorem chain_length (hd : 16 ≤ d) (hv : 2 ≤ v) :
    ∃ j : ℕ, (j:ℝ) ≤ 65 * √(d:ℝ) * v ∧
      shrink d ^ j ≤ exp (-v) ∧ 2*shrink d ^ j < 1 := by
  have hn : 1 ≤ √(d:ℝ) := localRate_ge hd
  have hn0 : 0 < √(d:ℝ) := by linarith
  have hv0 : 0 < v := by linarith
  let j := ⌈64 * √(d:ℝ) * v⌉₊
  have hj : 64 * √(d:ℝ) * v ≤ j := Nat.le_ceil _
  have hk : (j:ℝ) < 64 * √(d:ℝ) * v + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr : shrink d ^ j ≤ exp (-v) := by
    have he : shrink d ≤ exp (-(1/(64*√(d:ℝ)))) := by
      unfold shrink
      linarith [add_one_le_exp (-(1/(64*√(d:ℝ))))]
    refine (pow_le_pow_left₀ (shrink_pos hd).le he j).trans ?_
    rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨j, by nlinarith, hr, ?_⟩
  have h : 2*exp (-v) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    linarith [add_one_le_exp v]
  linarith

theorem unit_rough (hd : 16 ≤ d) (hf : OscOn (unitBall d) f) (hm : Measurable f)
    (hb : ∃ M, ∀ z, |f z| ≤ M) :
    RoughTail (unitBall d) f (1000000 * localRate d) := by
  obtain ⟨a,ha⟩ := median_exists (heatTime_pos hd one_pos) 0 hm hb
  refine ⟨a, ?_⟩
  intro t _
  let v := t / (1000000 * √(d:ℝ))
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 1 ≤ √(d:ℝ) := localRate_ge hd
  have hn0 : 0 < √(d:ℝ) := by linarith
  have ht : t = 1000000 * √(d:ℝ) * v := by unfold v; field_simp
  rw [neg_div]
  change _ ≤ (d:ℝ)^2 * exp (-v)
  rcases le_total v 2 with hv|hv
  · refine ((unitBall d).prob_le_one _).trans ?_
    rw [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)]
    have h1 := exp_le_exp.mpr (hv.trans (log_dim hd))
    rw [exp_log (dim_pos hd)] at h1
    nlinarith
  obtain ⟨j,hj,hr,hr'⟩ := chain_length hd hv
  have hstep : 8194*j + 1024*v ≤ t := by nlinarith
  refine ((unitBall d).prob_mono ?_).trans
    ((path_tail hd hf hm hb ha j hr' (1024*v)).trans ?_)
  · exact fun z hz => lt_of_le_of_lt hstep (show t < |f z - a| from hz)
  · rw [show -(1024*v)/1024 = -v by ring]
    have h1 : 16 + 2*(d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*(d:ℝ)),
      mul_le_mul_of_nonneg_right h1 (exp_pos (-v)).le]

theorem local_rough (hd : 16 ≤ d) : RoughUpper .parent 1000000 d := by
  intro Q f hf hn hb
  let g := f ∘ Q.affine
  have hg : space .parent .one (unitBall d) g := hf.to_unit
  have hN : seminorm .parent .one (unitBall d) g ≤ 1 :=
    (seminorm_to_unit .parent .one Q f).trans hn
  have h0 : OscOn (unitBall d) g := fun B hB =>
    ⟨(hg.at_ball (B := B) hB).integrable (by norm_num [Moment.power]),
      seminorm_unit_iff.mp hN B hB⟩
  obtain ⟨M,hM⟩ := hb
  obtain ⟨k,hm,hb',hk,hgk⟩ := h0.meas_rep ⟨M,fun x => hM (Q.affine x)⟩
  obtain ⟨a,ha⟩ := (unit_rough hd hk hm hb').congr hgk
  refine ⟨a, fun u hu => ?_⟩
  rw [← Q.prob_from_unit]
  exact ha u hu

theorem local_orders :
    SharpOrder .parent .one localRate ∧ SharpOrder .parent .two localRate :=
  local_orders_of_upper (C := 1000000) (by norm_num)
    ((eventually_ge_atTop 16).mono (fun _ hd => local_rough hd))

theorem local_one : SharpOrder .parent .one localRate := local_orders.1

theorem local_two : SharpOrder .parent .two localRate := local_orders.2

end EuclideanBallJN
