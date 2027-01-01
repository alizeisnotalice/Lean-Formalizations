module

public import Gap.Angular.Lemma63

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem real_hermitian_pair_components (a b : ℂ) :
    (a * star b).re = a.re*b.re + a.im*b.im := by
  simp [Complex.mul_re]

/-- The real part of the Hermitian angular pairing is the sum of its two
real component pairings. Both potentials use the same original law. -/
theorem lemma63_angular_energy_complex (hn : 0 < n) (h : SmoothPair ρ A)
    (G : Amb n → ℂ) (hRe : ContDiff ℝ ∞ (fun x ↦ (G x).re))
    (hIm : ContDiff ℝ ∞ (fun x ↦ (G x).im)) :
    let g₁ := fun x ↦ (G x).re
    let g₂ := fun x ↦ (G x).im
    ∃ u₁ u₂ : Amb n → ℝ, ContDiff ℝ ∞ u₁ ∧ ContDiff ℝ ∞ u₂ ∧
      (∫ x, u₁ x ∂round n) = 0 ∧ (∫ x, u₂ x ∂round n) = 0 ∧
      (∀ x, ‖x‖ = Real.sqrt n → -lapS u₁ x = ρ x*g₁ x - (∫ y,g₁ y ∂weighted ρ)) ∧
      (∀ x, ‖x‖ = Real.sqrt n → -lapS u₂ x = ρ x*g₂ x - (∫ y,g₂ y ∂weighted ρ)) ∧
      ∀ t : ℝ, 0 < t →
        let p := Real.toNNReal t
        let μ₁ := ∫ y,g₁ y ∂weighted ρ
        let μ₂ := ∫ y,g₂ y ∂weighted ρ
        let J₁ x := u₁ x - scalarRotationHeat hn p u₁ x + t*μ₁
        let J₂ x := u₂ x - scalarRotationHeat hn p u₂ x + t*μ₂
        (∀ x, ‖x‖ = Real.sqrt n → J₁ x = roundHeatPrimitive n t (fun y ↦ ρ y*g₁ y) x ∧
          J₂ x = roundHeatPrimitive n t (fun y ↦ ρ y*g₂ y) x) ∧
        chargeAngularAt hn p ρ A g₁ + chargeAngularAt hn p ρ A g₂ =
          normalDefect ρ A g₁ + normalDefect ρ A g₂ +
            (chargeCorrectedPair hn 0 ρ A g₁ u₁ - chargeCorrectedPair hn p ρ A g₁ u₁) +
            (chargeCorrectedPair hn 0 ρ A g₂ u₂ - chargeCorrectedPair hn p ρ A g₂ u₂) -
            2 * (mixedEnergy (weighted ρ) A g₁ J₁ + mixedEnergy (weighted ρ) A g₂ J₂) +
            (∫ x, g₁ x * roundHeatPrimitive n t (fun y ↦ ρ y*g₁ y) x ∂weighted ρ) +
            (∫ x, g₂ x * roundHeatPrimitive n t (fun y ↦ ρ y*g₂ y) x ∂weighted ρ) -
            t * (μ₁^2 + μ₂^2) := by
  obtain ⟨u₁,hu₁,hm₁,hD₁,hJ₁⟩ := lemma63_angular_energy hn h hRe
  obtain ⟨u₂,hu₂,hm₂,hD₂,hJ₂⟩ := lemma63_angular_energy hn h hIm
  refine ⟨u₁,u₂,hu₁,hu₂,hm₁,hm₂,hD₁,hD₂,?_⟩
  intro t ht
  obtain ⟨hB₁,he₁⟩ := hJ₁ t ht
  obtain ⟨hB₂,he₂⟩ := hJ₂ t ht
  refine ⟨fun x hx ↦ ⟨hB₁ x hx,hB₂ x hx⟩,?_⟩
  dsimp only
  rw [he₁,he₂]
  ring

end YauGap.Geometry
