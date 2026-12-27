module

public import EuclideanBallJN.Chain

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real
open Real

namespace EuclideanBallJN

variable {d : ℕ} {Q B : Ball d} {f : Point d → ℝ}

variable {t r c : ℝ} {E : Set (Point d)}

def localKernel (t r : ℝ) (x y : Point d) :=
  (closedBall x r).indicator (kernel t x) y

theorem localKernel_symm (t r : ℝ) (x y : Point d) :
    localKernel t r x y = localKernel t r y x := by
  simp only [localKernel, Set.indicator, mem_closedBall, dist_comm y x, kernel_symm t y x]

theorem localKernel_integral (t r : ℝ) (x : Point d) (E : Set (Point d)) :
    (∫ y in E, localKernel t r x y) = heat t x (closedBall x r ∩ E) := by
  unfold localKernel heat
  rw [setIntegral_indicator measurableSet_closedBall, inter_comm]

theorem localKernel_integrable (ht : 0 < t) (r : ℝ)
    {μ ν : Measure (Point d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (Function.uncurry (localKernel t r)) (μ.prod ν) := by
  let S := {p : Point d × Point d | dist p.2 p.1 ≤ r}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hk : Continuous (fun p : Point d × Point d => kernel t p.1 p.2) := by
    have h : (√(π*t))^d ≠ 0 := by positivity
    have := ht.ne'
    unfold kernel
    fun_prop
  have hfun : Function.uncurry (localKernel t r) =
      S.indicator (fun p : Point d × Point d => kernel t p.1 p.2) := by
    ext p
    simp [S, Function.uncurry, localKernel, Set.indicator, mem_closedBall]
  rw [hfun]
  apply Integrable.indicator _ hS
  exact Integrable.of_bound hk.aestronglyMeasurable (1/(√(π*t))^d)
    (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (kernel_pos ht _ _).le]
      exact kernel_bound ht _ _)

/-- At the chosen time the truncated kernel retains at least half its mass. -/
theorem retained_heat (hd : 16 ≤ d) (hr : 0 < r) (x : Point d) :
    1/2 ≤ heat (heatTime d r) x (closedBall x (r/8)) := by
  have ht := heatTime_pos hd hr
  have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hscale : 8*(d:ℝ) = (r/8)^2/(2*heatTime d r) := by
    rw [eq_div_iff (by positivity)]
    linarith only [heatTime_scale hd r]
  have he : exp (d - (r/8)^2/(2*heatTime d r)) ≤ 1/2 := by
    rw [← hscale, ← neg_sub, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (8*d-(d:ℝ))])
  have h1 := (heat_outside ht x (show 0 < r/8 by positivity)).trans he
  have h2 := heat_compl ht x (measurableSet_ball (ε := r/8) (x := x))
  exact le_trans (by linarith : 1/2 ≤ heat (heatTime d r) x (ball x (r/8)))
    (heat_mono ht x ball_subset_closedBall)

/-- Transfer estimates over the centers to an ordinary volume estimate. -/
theorem integrate_centers (hd : 16 ≤ d) (hr : 0 < r) (hE : MeasurableSet E)
    (hfin : volume E ≠ ∞) (C : Ball d)
    (hinner : ∀ y ∈ E, closedBall y (r/8) ⊆ C.region)
    (houter : ∀ x ∈ C.region, heat (heatTime d r) x (closedBall x (r/8) ∩ E) ≤ c) :
    volume.real E * (1/2) ≤ C.mass * c := by
  let t := heatTime d r
  let μ := volume.restrict E
  have : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hi := localKernel_integrable (μ := volume.restrict C.region) (ν := μ)
    (heatTime_pos hd hr) (r/8)
  have hl (y : Point d) (hy : y ∈ E) :
      1/2 ≤ ∫ x in C.region, localKernel t (r/8) x y := by
    simp_rw [localKernel_symm t _ _ y, localKernel_integral, inter_eq_self_of_subset_left
      (hinner y hy)]
    exact retained_heat hd hr y
  have hu (x : Point d) (hx : x ∈ C.region) :
      (∫ y in E, localKernel t (r/8) x y) ≤ c := by
    rw [localKernel_integral]
    exact houter x hx
  rw [Ball.mass, ← smul_eq_mul, ← smul_eq_mul, ← setIntegral_const, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const hfin)
    hi.integral_prod_right hE hl) ?_
  refine le_trans (le_of_eq (integral_integral_swap hi).symm) ?_
  exact setIntegral_mono_on hi.integral_prod_left (integrableOn_const C.vfinite.ne) C.meas hu

theorem boundary_layer (d : ℕ) (hr : 0 < r) (hr' : 2*r < 1) :
    (unitBall d).prob (ball 0 (1-2*r))ᶜ ≤ 2*d*r := by
  let U := unitBall d
  let D : Ball d := ⟨0,1-2*r,sub_pos.mpr hr'⟩
  have hs : D.region ⊆ U.region := ball_subset_ball (show 1-2*r ≤ 1 by linarith)
  change U.prob D.regionᶜ ≤ _
  rw [Ball.prob, ← sdiff_eq, measureReal_sdiff hs D.meas U.vfinite.ne]
  change (U.mass - D.mass) / U.mass ≤ _
  rw [D.mass_eq, div_le_iff₀ U.mass_pos]
  have h := one_add_mul_le_pow (show -2 ≤ -(2*r) by linarith) d
  rw [← sub_eq_add_neg] at h
  change U.mass - (1-2*r)^d * U.mass ≤ _
  linarith only [mul_le_mul_of_nonneg_right h U.mass_pos.le]

theorem local_average (hd : 16 ≤ d) (hr : 0 < r) (hr' : 2*r < 1)
    (hE : MeasurableSet E) (hc : 0 ≤ c)
    (h : ∀ x : Point d, ‖x‖ < 1-r →
      heat (heatTime d r) x (closedBall x (r/8) ∩ E) ≤ c) :
    (unitBall d).prob E ≤ 2*c + 2*d*r := by
  let U := unitBall d
  let C : Ball d := ⟨0,1-r,by linarith⟩
  let A := ball (0 : Point d) (1-2*r)
  have ha : MeasurableSet A := measurableSet_ball
  have h0 : A ⊆ U.region := ball_subset_ball (show 1-2*r ≤ 1 by linarith)
  have h1 : C.region ⊆ U.region := ball_subset_ball (show 1-r ≤ 1 by linarith)
  have hv : volume (A ∩ E) ≠ ∞ :=
    ((measure_mono (inter_subset_left.trans h0)).trans_lt U.vfinite).ne
  have hi : ∀ y ∈ A ∩ E, closedBall y (r/8) ⊆ C.region := by
    intro y hy
    have hy' : dist y 0 < 1-2*r := hy.1
    exact closedBall_subset_ball' (show r/8 + dist y 0 < 1-r by linarith)
  have ho : ∀ x ∈ C.region, heat (heatTime d r) x (closedBall x (r/8) ∩ (A ∩ E)) ≤ c := by
    intro x hx
    have hx' : dist x 0 < 1-r := hx
    rw [dist_zero_right] at hx'
    exact (heat_mono (heatTime_pos hd hr) x
      (inter_subset_inter_right _ inter_subset_right)).trans (h x hx')
  have hh := integrate_centers hd hr (ha.inter hE) hv C hi ho
  have hu : U.prob (A ∩ E) ≤ 2*c := by
    rw [Ball.prob, inter_eq_self_of_subset_right (inter_subset_left.trans h0),
      div_le_iff₀ U.mass_pos]
    have hm : C.mass ≤ U.mass := measureReal_mono h1 U.vfinite.ne
    linarith only [hh, mul_le_mul_of_nonneg_right hm hc]
  refine le_trans (Ball.prob_cover ?_) (add_le_add hu (boundary_layer d hr hr'))
  intro x _ hx
  by_cases ha' : x ∈ A
  · exact Or.inl ⟨ha',hx⟩
  · exact Or.inr ha'

end EuclideanBallJN
