module
public import Gap.Core.SmoothApproximation

/-! # Transfer identities involving the first derivative from smooth functions to C¹ -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
namespace YauGap.Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def jet (f : E → ℝ) (x : E) := (x, f x, fderiv ℝ f x)

omit [FiniteDimensional ℝ E] in
theorem continuous_jet {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (jet f) :=
  continuous_id.prodMk (hf.continuous.prodMk (hf.continuous_fderiv (by simp)))

theorem integral_jet_zero [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (H : E × ℝ × (E →L[ℝ] ℝ) → V) (hH : Continuous H)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → (∫ x, H (jet g x) ∂μ) = 0)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) : (∫ x, H (jet f x) ∂μ) = 0 := by
  have hi (g : E → ℝ) (hg : ContDiff ℝ 1 g) : Integrable (fun x => H (jet g x)) μ := by
    have hc := hH.comp (continuous_jet hg)
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
      (hμ.mono fun x hx => hC x hx)
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,hD⟩ := compact_modulus hH (hK.image (continuous_jet hf)) hε
  obtain ⟨g,hg,hgf⟩ := smooth_approx hf hK (half_pos hδ)
  have he : ∀ᵐ x ∂μ, ‖H (jet g x) - H (jet f x)‖ ≤ ε := by
    filter_upwards [hμ] with x hx
    rw [← dist_eq_norm]
    apply hD _ (mem_image_of_mem (jet f) hx)
    rw [mem_ball,jet,jet,Prod.dist_eq,Prod.dist_eq,dist_self,max_lt_iff,max_lt_iff]
    exact ⟨hδ,(hgf x hx).1.trans_lt (half_lt_self hδ),(hgf x hx).2.trans_lt (half_lt_self hδ)⟩
  have hu := norm_integral_le_of_norm_le_const he
  rw [integral_sub (hi g (hg.of_le (by simp))) (hi f hf),h g hg,zero_sub,norm_neg] at hu
  simpa only [probReal_univ,mul_one,zero_add] using hu

end YauGap.Approximation
