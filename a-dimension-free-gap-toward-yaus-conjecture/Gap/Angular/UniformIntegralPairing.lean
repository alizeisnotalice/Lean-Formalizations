module

public import Gap.Angular.UniformVolumeHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

/-- Uniformly bounded approximate fields can be tested against a fixed
integrable field on the round probability space. -/
theorem round_integral_inner_of_ae_uniform_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Amb n → E} (hF : Integrable F (round n))
    {u : ℕ → Amb n → E} {v : Amb n → E} (hu : ∀ j, AEStronglyMeasurable (u j) (round n))
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ j, ∀ᵐ x ∂round n, ‖u j x‖ ≤ M)
    (hPoint : ∀ᵐ x ∂round n, Tendsto (fun j ↦ u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j ↦ ∫ x,⟪F x,u j x⟫_ℝ ∂round n) atTop
      (𝓝 (∫ x,⟪F x,v x⟫_ℝ ∂round n)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M*‖F x‖) ?_ ?_
    (hF.norm.const_mul M) ?_
  · exact Eventually.of_forall (fun j ↦ hF.aestronglyMeasurable.inner (hu j))
  · exact Eventually.of_forall (fun j ↦ (hB j).mono fun x hx ↦ by
      rw [Real.norm_eq_abs,mul_comm]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  · exact hPoint.mono fun x hx ↦ (tendsto_const_nhds (x := F x)).inner (𝕜 := ℝ) hx

end YauGap.Geometry
