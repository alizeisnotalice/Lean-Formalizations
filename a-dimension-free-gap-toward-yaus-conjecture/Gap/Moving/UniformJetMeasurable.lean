module

public import Gap.Moving.UniformJetProduct

@[expose] public noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology

namespace YauGap.Moving

open YauGap.Geometry

/-- Uniform first jets on the physical support have the needed measurable
representatives under every finite law on that sphere. -/
theorem uniform_jet_aestronglyMeasurable {n : ℕ} {τ : Measure (Amb n)}
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n)
    {F : Amb n → ℝ} {D : Amb n → Amb n}
    (hA : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |F x-f x| ≤ δ ∧ ‖D x-gradS f x‖ ≤ δ) :
    AEStronglyMeasurable F τ ∧ AEStronglyMeasurable D τ := by
  let δ (j : ℕ) : ℝ := 1/(↑j+1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hδT : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hfA using fun j => hA (δ j) (hδ j)
  have hL (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      Tendsto (fun j => f j y) atTop (𝓝 (F y)) ∧
      Tendsto (fun j => gradS (f j) y) atTop (𝓝 (D y)) := by
    constructor <;> rw [tendsto_iff_dist_tendsto_zero]
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq,abs_sub_comm]; exact (hfA j y hy).1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT
        (fun _ => dist_nonneg) (fun j => by rw [dist_eq_norm,norm_sub_rev]; exact (hfA j y hy).2)
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).continuous.aestronglyMeasurable)
      (hτ.mono fun x hx => (hL x hx).1),
    aestronglyMeasurable_of_tendsto_ae atTop (fun j =>
      (contDiff_gradS (hf j)).continuous.aestronglyMeasurable) (hτ.mono fun x hx => (hL x hx).2)⟩

end YauGap.Moving
