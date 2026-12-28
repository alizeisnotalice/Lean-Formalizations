module

public import R552.CircleMean
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

/-! An unconditional counterexample below exponent one. -/

noncomputable section

open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace R552

/-- Exact degree-one cosine mean at exponent one. -/
theorem cosineCircleMean_one : cosineCircleMean 1 = 2 / π := by
  unfold cosineCircleMean
  congr 1
  calc
    (∫ t in -(π / 2)..π / 2, |cos t| ^ (1 : ℝ)) =
        ∫ t in -(π / 2)..π / 2, cos t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith [pi_pos])]
      intro t ht
      change |cos t| ^ (1:ℝ)=cos t
      rw [Real.rpow_one, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ht)]
    _ = 2 := by rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num

/-- The right limit of the exact degree-one mean at exponent zero. -/
theorem cosineCircleMean_tendsto_zero :
    Tendsto cosineCircleMean (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hn : -(π / 2) ≤ π / 2 := by linarith [pi_pos]
  have hp : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), 0 < p := eventually_mem_nhdsWithin
  have hlim :
      Tendsto (fun p : ℝ => ∫ t in -(π / 2)..π / 2, |cos t| ^ p)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in -(π / 2)..π / 2, (1 : ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · filter_upwards [hp] with p hpp
      exact (continuous_cos.abs.rpow_const (fun _ => Or.inr hpp.le)).aestronglyMeasurable
    · filter_upwards [hp] with p hpp
      exact ae_of_all _ (fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_one (abs_nonneg _) (abs_cos_le_one t) hpp.le)
    · exact continuous_const.intervalIntegrable _ _
    · have hne : ∀ᵐ t : ℝ, t ≠ π / 2 := by
        rw [ae_iff]
        rw [show {a : ℝ | ¬a ≠ π/2} = {π/2} by ext a; simp]
        exact measure_singleton _
      filter_upwards [hne] with t ht hti
      rw [uIoc_of_le hn] at hti
      have htpos := cos_pos_of_mem_Ioo ⟨hti.1, lt_of_le_of_ne hti.2 ht⟩
      simp only [abs_of_pos htpos, Real.rpow_def_of_pos htpos]
      have H : Continuous (fun p : ℝ => exp (log (cos t) * p)) :=
        continuous_exp.comp (continuous_const.mul continuous_id)
      have hH := H.continuousAt (x:=(0:ℝ))
      have ht : Tendsto (fun p : ℝ=>exp (log (cos t)*p)) (𝓝[>] (0:ℝ)) (𝓝 (exp (log (cos t)*0))) := hH.tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
  have hconst : (∫ t in -(π / 2)..π / 2, (1 : ℝ)) = π := by
    rw [intervalIntegral.integral_const]
    simp
  have H := hlim.div_const π
  rw [hconst,div_self pi_ne_zero] at H
  exact H


/-- The true sharp degree-one evaluation constant at exponent one. -/
theorem linearCircleConstant_one : linearCircleConstant 1 = π / 2 := by
  rw [linearCircleConstant_eq_inv_mean (by norm_num : (0 : ℝ) < 1), cosineCircleMean_one]
  rw [inv_div]

/-- Sharp degree-one evaluation constant divided by the manuscript's normalizer. -/
def normalizedLinearCircleConstant (p : ℝ) : ℝ :=
  linearCircleConstant p / (1 + p / 2)

/-- After normalization the degree-one constant still tends to one as (p \downarrow 0). -/
theorem normalizedLinearCircleConstant_tendsto_zero :
    Tendsto normalizedLinearCircleConstant (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hden : Tendsto (fun p : ℝ => 1 + p / 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h : Continuous (fun p : ℝ => 1 + p / 2) :=
      continuous_const.add (continuous_id.div_const _)
    have H := h.continuousAt (x:=(0:ℝ))
    have ht : Tendsto (fun p : ℝ => 1+p/2) (𝓝[>] (0:ℝ)) (𝓝 (1+0/2)) := H.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have h := (cosineCircleMean_tendsto_zero.inv₀ one_ne_zero).div hden one_ne_zero
  simp only [inv_one, div_one] at h
  apply h.congr'
  have hp : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), 0 < p := eventually_mem_nhdsWithin
  filter_upwards [hp] with p hpp
  simp [normalizedLinearCircleConstant, linearCircleConstant_eq_inv_mean hpp]

/-- Degree one gives a strict reversal of the claimed all-positive-exponent monotonicity. -/
theorem linearCircleConstant_counterexample :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      normalizedLinearCircleConstant p < normalizedLinearCircleConstant 1 := by
  have hvalue : 1 < normalizedLinearCircleConstant 1 := by
    rw [normalizedLinearCircleConstant, linearCircleConstant_one, lt_div_iff₀ (by norm_num)]
    linarith [pi_gt_three]
  have hlt := (tendsto_order.mp normalizedLinearCircleConstant_tendsto_zero).2 _ hvalue
  have hp : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), 0 < p := eventually_mem_nhdsWithin
  have hlt1 : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact (hp.and (hlt1.and hlt)).exists

end R552
