module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter
open scoped InnerProductSpace Topology

theorem real_Lp_normSq {M : Type*} [MeasurableSpace M] (μ : Measure M) (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]

/-- Strong L² convergence from dominated convergence of named scalar
representatives. In particular, no evaluation of an L² equivalence
class is assumed to commute with a time limit. -/
theorem lp_tendsto_of_pointwise_bounded
    {T M : Type*} [MeasurableSpace M] {l : Filter T} [l.IsCountablyGenerated]
    (μ : Measure M) [IsFiniteMeasure μ] (F : T → Lp ℝ 2 μ) (F₀ : Lp ℝ 2 μ)
    (g : T → M → ℝ) (g₀ : M → ℝ) (C : ℝ)
    (hRep : ∀ᶠ t in l, F t =ᵐ[μ] g t) (hRep₀ : F₀ =ᵐ[μ] g₀)
    (hDom : ∀ᶠ t in l, ∀ᵐ x ∂μ, |g t x - g₀ x| ≤ C)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun t => g t x) l (𝓝 (g₀ x))) :
    Tendsto F l (𝓝 F₀) := by
  have hSq : Tendsto (fun t => ∫ x, (g t x - g₀ x) ^ 2 ∂μ) l (𝓝 0) := by
    have ht : Tendsto (fun t => ∫ x, (g t x - g₀ x) ^ 2 ∂μ) l (𝓝 (∫ _ : M, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ : M => C ^ 2)
      · filter_upwards [hRep] with t ht
        exact (((Lp.aestronglyMeasurable (F t)).congr ht).sub
          ((Lp.aestronglyMeasurable F₀).congr hRep₀)).pow 2
      · filter_upwards [hDom] with t ht
        exact ht.mono fun x hx => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hx _
      · exact integrable_const _
      · filter_upwards [hLim] with x hx
        have hConst : Tendsto (fun _ : T => g₀ x) l (𝓝 (g₀ x)) := tendsto_const_nhds
        simpa only [sub_self, zero_pow two_ne_zero] using (hx.sub hConst).pow 2
    simpa using ht
  have hEq : (fun t => ∫ x, (g t x - g₀ x) ^ 2 ∂μ) =ᶠ[l]
      fun t => ‖F t - F₀‖ ^ 2 := by
    filter_upwards [hRep] with t ht
    rw [real_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [ht, hRep₀, Lp.coeFn_sub (F t) F₀] with x hx hx₀ hs
    change (g t x - g₀ x) ^ 2 = ((F t - F₀) x) ^ 2
    rw [hs, Pi.sub_apply, hx, hx₀]
  have hSq' := hSq.congr' hEq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hRoot : Tendsto (fun t => Real.sqrt (‖F t - F₀‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hSq'
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hRoot

end YauGap.Recovery
