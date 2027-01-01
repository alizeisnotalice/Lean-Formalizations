module

public import Gap.Recovery.ObservedGradientSplit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ContDiff Topology

/-- The quantitative finite-input estimate in the proof of (M:30).
The scalar displacement exception retains its full mass and the remaining
terms are linear in the chosen tolerance, uniformly in the sphere dimension. -/
theorem actual_averaged_gradient_probability {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n →
      ∀ (μ : Measure (Amb n)) [IsFiniteMeasure μ],
      (∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) →
      ∀ {f ρ b : Amb n → ℝ}, ContDiff ℝ ∞ f → Continuous ρ → Continuous b →
      (∀ᵐ y ∂μ, f y ∈ Icc c C) →
      ∀ (s t h η : ℝ), 0 < s → 0 < t → 0 < h → 0 < η →
      (∀ x, ‖x‖ = Real.sqrt n → ρ x*b x = -s*lapS f x) →
      ∀ (d : ℝ), 0 < d → d < c/8 →
      (∫ r in h..2*h, ∫ y, pairHeat n t (fun _ => largeGradientIndicator t η f) r y ∂μ) ≤
        (∫ r in h..2*h, ∫ y, pairHeat n t (largeDisplacementIndicator d f) r y ∂μ) +
          (2*K*d*(μ Set.univ).toReal + (K*d*t)*
            (∫ r in h..2*h, ∫ y, pairHeat n t
              (fun _ => displacementRangeError f ρ b s c C) r y ∂μ))/η^2 := by
  obtain ⟨K,hK,hBound⟩ := narrow_displacement_heat_average hc hC
  refine ⟨K,hK,?_⟩
  intro n hn μ hμf hμ f ρ b hf hρ hb hAmp s t h η hs ht hh hη hCharge d hd hd'
  have hh₁ := actual_observed_gradient_split hn μ hμ hf ht hh hη d
  have hh₂ := hBound n hn μ hμ hf hρ hb hAmp s t h hs ht hh hCharge d hd hd'
  refine hh₁.trans (add_le_add_right ?_ _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh₂ (sq_nonneg η)

end YauGap.Recovery
