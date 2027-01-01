module

public import Gap.Angular.ActualClippedEnergy
public import Gap.Selection.RoundRellich
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap

open YauGap.Selection

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure X}

theorem tendsto_toLp_of_norm_sq_difference {F : ℕ → X → H} {f : X → H}
    (hF : ∀ j, MemLp (F j) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun j ↦ ∫ x, ‖F j x-f x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (hF j).toLp (F j)) atTop (𝓝 (hf.toLp f)) := by
  have hEq (j : ℕ) : ‖(hF j).toLp (F j) - hf.toLp f‖^2 =
      ∫ x, ‖F j x-f x‖^2 ∂μ := by
    apply lp_norm_sq_eq_of_ae
    filter_upwards [(hF j).coeFn_toLp, hf.coeFn_toLp,
      Lp.coeFn_sub ((hF j).toLp (F j)) (hf.toLp f)] with x hx hy hz
    rw [hz, Pi.sub_apply,hx,hy]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := Real.continuous_sqrt.continuousAt (x := 0) |>.tendsto.comp h
  simpa only [Function.comp_def, ← hEq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh

theorem abs_integral_boundedOperator_inner_le
    {Q : X → H →L[ℝ] H} (hQ : AEStronglyMeasurable Q μ) (hQn : ∀ᵐ x ∂μ, ‖Q x‖ ≤ 1)
    {f g : X → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪Q x (f x), g x⟫) μ ∧
      |∫ x, ⟪Q x (f x), g x⟫ ∂μ| ≤
        Real.sqrt (∫ x, ‖f x‖^2 ∂μ) * Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  have hm : AEStronglyMeasurable (fun x ↦ ⟪Q x (f x),g x⟫) μ :=
    ((ContinuousLinearMap.apply ℝ H).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hQ).inner
      hg.aestronglyMeasurable
  have hi : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ :=
    memLp_one_iff_integrable.mp (hf.norm.mul hg.norm)
  have hB : ∀ᵐ x ∂μ, ‖⟪Q x (f x),g x⟫‖ ≤ ‖f x‖ * ‖g x‖ := by
    filter_upwards [hQn] with x hx
    rw [Real.norm_eq_abs]
    have hh := (Q x).le_opNorm (f x)
    have hQf : ‖Q x (f x)‖ ≤ ‖f x‖ :=
      hh.trans (mul_le_of_le_one_left (norm_nonneg _) hx)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hQf (norm_nonneg _))
  refine ⟨hi.mono' hm hB, abs_integral_le_integral_abs.trans ?_⟩
  have h1 := integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ abs_nonneg _))
    hi (hB.mono (fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx))
  have h2 := integral_abs_mul_le_sqrt_mul_sqrt hf.norm hg.norm
  simp only [abs_of_nonneg (norm_nonneg _)] at h2
  exact h1.trans h2

theorem tendsto_boundedOperator_quadratic
    {Q : X → H →L[ℝ] H} (hQ : AEStronglyMeasurable Q μ) (hQn : ∀ᵐ x ∂μ, ‖Q x‖ ≤ 1)
    {F : ℕ → X → H} {f : X → H} (hF : ∀ j, MemLp (F j) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun j ↦ ∫ x, ‖F j x-f x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, ⟪Q x (F j x), F j x⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪Q x (f x),f x⟫ ∂μ)) := by
  let d (j : ℕ) (x : X) := F j x - f x
  let V j := ∫ x, ⟪Q x (d j x), F j x⟫ ∂μ
  let W j := ∫ x, ⟪Q x (f x), d j x⟫ ∂μ
  have hd (j : ℕ) : MemLp (d j) 2 μ := (hF j).sub hf
  have hVE j := abs_integral_boundedOperator_inner_le hQ hQn (hd j) (hF j)
  have hWE j := abs_integral_boundedOperator_inner_le hQ hQn hf (hd j)
  have hDiff j :
      (∫ x, ⟪Q x (F j x), F j x⟫ ∂μ) - (∫ x, ⟪Q x (f x),f x⟫ ∂μ) = V j + W j := by
    rw [← integral_sub (abs_integral_boundedOperator_inner_le hQ hQn (hF j) (hF j)).1
      (abs_integral_boundedOperator_inner_le hQ hQn hf hf).1,
      ← integral_add (hVE j).1 (hWE j).1]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x ↦ by simp only [d,map_sub,inner_sub_left,inner_sub_right]; ring)
  have hD : Tendsto (fun j ↦ Real.sqrt (∫ x, ‖d j x‖^2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h
  have hLp := tendsto_toLp_of_norm_sq_difference hF hf h
  have hL : Tendsto (fun j ↦ √(∫ x, ‖F j x‖^2 ∂μ)) atTop (𝓝 ‖hf.toLp f‖) := by
    simpa only [← lp_norm_sq_eq_of_ae _ _ ((hF _).coeFn_toLp),Real.sqrt_sq (norm_nonneg _)] using hLp.norm
  have hB (j : ℕ) :
      |(∫ x, ⟪Q x (F j x), F j x⟫ ∂μ) - (∫ x, ⟪Q x (f x),f x⟫ ∂μ)| ≤
        √(∫ x, ‖d j x‖^2 ∂μ) * √(∫ x, ‖F j x‖^2 ∂μ) +
          √(∫ x, ‖f x‖^2 ∂μ) * √(∫ x, ‖d j x‖^2 ∂μ) := by
    rw [hDiff]
    exact (abs_add_le _ _).trans (add_le_add (hVE j).2 (hWE j).2)
  have hT := (hD.mul hL).add (hD.const_mul (√(∫ x, ‖f x‖^2 ∂μ)))
  simp only [zero_mul,mul_zero,add_zero] at hT
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hT (fun _ ↦ norm_nonneg _) (fun j ↦ by simpa only [Real.norm_eq_abs] using hB j)

end YauGap
