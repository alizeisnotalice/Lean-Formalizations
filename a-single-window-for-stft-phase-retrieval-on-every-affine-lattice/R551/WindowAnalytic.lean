module

public import R551.Window
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Real analyticity and rapid pointwise decay of the explicit window. -/

namespace R551

open Filter Topology

private theorem analyticAt_real_cos (x : ℝ) : AnalyticAt ℝ Real.cos x :=
  Real.analyticAt_cos

private theorem analyticAt_realPow_of_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) (a : ℝ) :
    AnalyticAt ℝ (fun z => f z ^ a) x := by
  have hlog : AnalyticAt ℝ (fun y => Real.log (f y)) x :=
    (analyticAt_log hpos).comp hf
  apply ((hlog.mul (analyticAt_const (v:=a))).rexp').congr
  filter_upwards [hf.continuousAt.eventually (eventually_gt_nhds hpos)] with z hz
  exact (Real.rpow_def_of_pos hz a).symm

private theorem analyticAt_radius {d : ℕ} (x : Space d) :
    AnalyticAt ℝ radius x := by
  have hsq : AnalyticAt ℝ (fun y : Space d => ‖y‖ ^ 2) x := by
    have eqnorm : (fun y : Space d => ‖y‖ ^ 2) =
        fun y => ∑ i : Fin d, (y i) ^ 2 := by
      funext y
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]
    rw [eqnorm]
    apply Finset.analyticAt_fun_sum
    intro i hi
    exact ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d => ℝ) i).analyticAt x).pow 2
  change AnalyticAt ℝ (fun y : Space d => Real.sqrt (1 + ‖y‖^2)) x
  simp only [Real.sqrt_eq_rpow]
  exact analyticAt_realPow_of_pos (f := fun y : Space d => 1 + ‖y‖^2) (analyticAt_const.add hsq) (by positivity) _

/-- Every factor of the displayed explicit window is real analytic on the
entire Euclidean domain. -/
theorem explicitWindow_analytic {d : ℕ} :
    AnalyticOnNhd ℝ (explicitWindow (d := d)) Set.univ := by
  intro x _
  have hr := analyticAt_radius x
  have hs : AnalyticAt ℝ (fun y : Space d => Real.sqrt (radius y)) x := by
    simp only [Real.sqrt_eq_rpow]
    exact analyticAt_realPow_of_pos hr (radius_pos x) _
  have hc : AnalyticAt ℝ (fun y : Space d => Real.cos (Real.log (radius y))) x :=
    (analyticAt_real_cos _).comp ((analyticAt_log (radius_pos x)).comp hr)
  have hd : AnalyticAt ℝ decay x := hs.add (hr.mul (analyticAt_const.sub hc))
  have hp : AnalyticAt ℝ phase x := analyticAt_realPow_of_pos hr (radius_pos x) _
  have hcp : AnalyticAt ℝ (fun y : Space d => Real.cos (phase y)) x :=
    (analyticAt_real_cos _).comp hp
  exact hd.neg.rexp'.mul (analyticAt_const.add hcp)

/-- Multiplying the window by any polynomial weight in the norm still gives
a limit of zero at spatial infinity. -/
theorem explicitWindow_rapid_pointwise_decay {d : ℕ} (m : ℕ) :
    Tendsto (fun x : Space d => ‖x‖ ^ m * explicitWindow x)
      (Bornology.cobounded (Space d)) (𝓝 0) := by
  have hr : ∀ x : Space d, ‖x‖ ≤ radius x := by
    intro x
    unfold radius
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hs : Tendsto (fun x : Space d => Real.sqrt (radius x))
      (Bornology.cobounded (Space d)) atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_mono hr tendsto_norm_cobounded_atTop
  have hlimit : Tendsto (fun x : Space d =>
      3 * (Real.sqrt (radius x) ^ (2 * m) * Real.exp (-Real.sqrt (radius x))))
      (Bornology.cobounded (Space d)) (𝓝 (3 * 0)) :=
    tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m)).comp hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hlimit)
  · intro x
    exact mul_nonneg (pow_nonneg (norm_nonneg x) _) (explicitWindow_pos x).le
  · intro x
    calc
      ‖x‖ ^ m * explicitWindow x ≤ ‖x‖ ^ m * (3 * Real.exp (-Real.sqrt (radius x))) :=
        mul_le_mul_of_nonneg_left (window_le_three_exp_neg_sqrt_radius x) (by positivity)
      _ ≤ radius x ^ m * (3 * Real.exp (-Real.sqrt (radius x))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr x) _) (by positivity)
      _ = _ := by
        dsimp
        rw [pow_mul, Real.sq_sqrt (radius_pos x).le]
        ring

end R551
