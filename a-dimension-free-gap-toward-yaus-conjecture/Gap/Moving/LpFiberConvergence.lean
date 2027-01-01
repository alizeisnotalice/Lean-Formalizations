module

public import Gap.Moving.SobolevOperators
public import Mathlib.MeasureTheory.Function.UniformIntegrable

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace YauGap.Moving

variable {X F G : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Dominated pointwise convergence in the actual L² classes. -/
theorem tendsto_Lp2_of_ae_domination {D : Type*} [NormedAddCommGroup D]
    (f : ℕ → Lp F 2 μ) (g : Lp F 2 μ) (d : Lp D 2 μ)
    (hbound : ∀ j, ∀ᵐ x ∂μ, ‖f j x‖ ≤ ‖d x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto f atTop (𝓝 g) := by
  have h₁ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h₂ : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hD : UnifIntegrable (fun _ : ℕ => (d : X → D)) 2 μ :=
    unifIntegrable_const h₁ h₂ (Lp.memLp d)
  have hF : UnifIntegrable (fun j => (f j : X → F)) 2 μ := by
    rw [unifIntegrable_iff] at hD ⊢
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hD ε hε
    refine ⟨δ,hδ,fun j s hs => ?_⟩
    exact (eLpNorm_mono_ae (Lp.aestronglyMeasurable (f j)).restrict
      (ae_restrict_of_ae (hbound j))).trans (h j s hs)
  have he := tendsto_Lp_finite_of_tendsto_ae h₁ h₂ (fun j => Lp.aestronglyMeasurable (f j))
    (Lp.memLp g) hF hlim
  change Tendsto (fun j => eLpNorm ((f j : X → F) - (g : X → F)) 2 μ) atTop (𝓝 0) at he
  have hh : (fun j => eLpNorm ((f j : X → F) - (g : X → F)) 2 μ) =
      (fun j => eLpNorm (f j-g) 2 μ) := by
    funext j
    exact eLpNorm_congr_ae (Lp.coeFn_sub (f j) g).symm
  rw [hh] at he
  rw [tendsto_iff_dist_tendsto_zero]
  have hnorm := ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp he
  simpa only [Function.comp_def, ENNReal.toReal_zero, dist_eq_norm, Lp.norm_def] using hnorm

omit [IsFiniteMeasure μ] in
theorem norm_lpFiber_le (T : X → F →L[ℝ] G) (hT : AEStronglyMeasurable T μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖T x‖ ≤ C) (u : Lp F 2 μ) :
    ‖lpFiber T hT C hC u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpFiber_ae T hT C hC u, hC] with x hx hCx
  rw [hx]
  exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hCx (norm_nonneg _))

/-- Varying bounded fibre operators with a pointwise limit act strongly
on sequences of L² classes. -/
theorem tendsto_lpFiber (T : ℕ → X → F →L[ℝ] G) (S : X → F →L[ℝ] G)
    (hT : ∀ j, AEStronglyMeasurable (T j) μ) (hS : AEStronglyMeasurable S μ)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ j, ∀ᵐ x ∂μ, ‖T j x‖ ≤ C) (hSC : ∀ᵐ x ∂μ, ‖S x‖ ≤ C)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun j => T j x) atTop (𝓝 (S x)))
    (u : ℕ → Lp F 2 μ) (v : Lp F 2 μ) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j => lpFiber (T j) (hT j) C (hC j) (u j)) atTop
      (𝓝 (lpFiber S hS C hSC v)) := by
  let U := fun j => lpFiber (T j) (hT j) C (hC j)
  let V := lpFiber S hS C hSC
  have hfix : Tendsto (fun j => U j v) atTop (𝓝 (V v)) := by
    have hD : MemLp (fun x => C * ‖v x‖) 2 μ := (Lp.memLp v).norm.const_mul C
    let d := hD.toLp (fun x => C * ‖v x‖)
    apply tendsto_Lp2_of_ae_domination (d := d)
    · intro j
      filter_upwards [lpFiber_ae (T j) (hT j) C (hC j) v, hC j, hD.coeFn_toLp] with x hx hc hd
      change ‖U j v x‖ ≤ ‖d x‖
      rw [show U j v x = T j x (v x) from hx, show d x = C * ‖v x‖ from hd,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀ (norm_nonneg _))]
      exact ((T j x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    · have hAE : ∀ᵐ x ∂μ, ∀ j, U j v x = T j x (v x) :=
        ae_all_iff.mpr (fun j => lpFiber_ae (T j) (hT j) C (hC j) v)
      filter_upwards [hconv,hAE,lpFiber_ae S hS C hSC v] with x hx hj hV
      simp only [hj, show V v x = S x (v x) from hV]
      exact ((ContinuousLinearMap.apply ℝ G (v x)).continuous.continuousAt.tendsto.comp hx)
  have hdiff : Tendsto (fun j => U j (u j - v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun j => norm_lpFiber_le (T j) (hT j) (hC j) (u j-v))
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hu.sub (tendsto_const_nhds (x := v))).norm.const_mul C)
  have he := hdiff.add hfix
  simpa only [map_sub, sub_add_cancel, zero_add] using he

end YauGap.Moving
