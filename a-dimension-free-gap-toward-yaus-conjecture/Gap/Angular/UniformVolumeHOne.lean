module

public import Gap.Angular.WeakOuterHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- Uniform smooth first-jet approximation on the physical sphere
gives the true volume H¹ graph. -/
theorem volumeHOne_of_uniform_jet_approx {V : Amb n → ℝ} {dV : Amb n → Amb n}
    (hApprox : ∀ ε > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |V x-f x| ≤ ε ∧ ‖dV x-gradS f x‖ ≤ ε) :
    VolumeHOne V dV := by
  let μ := round n
  let δ (j : ℕ) : ℝ := 1/(↑j+1)
  have hδ j : 0 < δ j := by unfold δ; positivity
  have hLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hF hA using fun j ↦ hApprox (δ j) (hδ j)
  have hFbound : ∀ᵐ x ∂μ, ∀ j, ‖f j x-V x‖ ≤ δ j := (round_support n).mono fun x hx j ↦ by
    simpa only [Real.norm_eq_abs,abs_sub_comm] using (hA j x hx).1
  have hDbound : ∀ᵐ x ∂μ, ∀ j, ‖gradS (f j) x-dV x‖ ≤ δ j := (round_support n).mono fun x hx j ↦ by
    simpa only [norm_sub_rev] using (hA j x hx).2
  have hFV : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f j x) atTop (𝓝 (V x)) := by
    filter_upwards [hFbound] with x hx
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ ↦ dist_nonneg) (fun j ↦ by simpa only [dist_eq_norm] using hx j)
  have hFD : ∀ᵐ x ∂μ, Tendsto (fun j ↦ gradS (f j) x) atTop (𝓝 (dV x)) := by
    filter_upwards [hDbound] with x hx
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ ↦ dist_nonneg) (fun j ↦ by simpa only [dist_eq_norm] using hx j)
  have hVm := aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ (hF j).continuous.aestronglyMeasurable) hFV
  have hDm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun j ↦ (contDiff_gradS (hF j)).continuous.aestronglyMeasurable) hFD
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) (hF 0).continuous.continuousOn
  obtain ⟨D,hD⟩ := norm_ae_bounded_round (round_support n) (contDiff_gradS (hF 0)).continuous.continuousOn
  have hV : MemLp V 2 μ := MemLp.of_bound hVm (δ 0+C) (by
    filter_upwards [hFbound,hC] with x hx hc
    exact (norm_le_norm_sub_add (V x) (f 0 x)).trans (add_le_add (by rw [norm_sub_rev]; exact hx 0) hc))
  have hVD : MemLp dV 2 μ := MemLp.of_bound hDm (δ 0+D) (by
    filter_upwards [hDbound,hD] with x hx hc
    exact (norm_le_norm_sub_add (dV x) (gradS (f 0) x)).trans (add_le_add (by rw [norm_sub_rev]; exact hx 0) hc))
  have hSq := hLim.pow 2
  simp only [zero_pow (by decide : 2 ≠ 0)] at hSq
  refine ⟨hV,hVD,f,hF,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSq
      (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) (fun j ↦ ?_)
    rw [← show (∫ _ : Amb n, (δ j)^2 ∂μ) = (δ j)^2 by simp [μ]]
    apply integral_mono_ae
      ((MemLp.sub (memLp_roundSupport (round_support n) (hF j).continuous) hV).integrable_sq) (integrable_const _)
    exact hFbound.mono fun x hx ↦ by
      change (f j x-V x)^2 ≤ _
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hx j) 2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSq
      (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)) (fun j ↦ ?_)
    rw [← show (∫ _ : Amb n, (δ j)^2 ∂μ) = (δ j)^2 by simp [μ]]
    apply integral_mono_ae
      ((MemLp.sub (memLp_roundSupport (round_support n) (contDiff_gradS (hF j)).continuous) hVD).integrable_norm_pow
        (by norm_num)) (integrable_const _)
    exact hDbound.mono fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hx j) 2

end YauGap.Geometry
