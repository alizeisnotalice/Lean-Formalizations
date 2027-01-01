module

public import Gap.Angular.WeakAngularEnergyIdentity
public import Gap.Angular.ComplexAngularIdentity

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Formula (A:12) on complex L² inputs, in the real Hermitian convention.
Real and imaginary parts pass through the same physical load, time primitive,
stress form and rotation heat. -/
theorem weak_angular_energy_identity_complex (hn : 0 < n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) (G : Lp ℂ 2 (round n)) :
    let g₁ := Complex.reCLM.compLp G
    let g₂ := Complex.imCLM.compLp G
    let f₁ := weakChargeLoad h g₁
    let f₂ := weakChargeLoad h g₂
    let J₁ := roundPrimitiveGraphMap hn ht.le f₁
    let J₂ := roundPrimitiveGraphMap hn ht.le f₂
    let T := Real.toNNReal t
    weakChargeAngular hn h T g₁ + weakChargeAngular hn h T g₂ =
      weakChargeAngular hn h 0 g₁ + weakChargeAngular hn h 0 g₂ +
        weakChargeHeatEnergy hn h T g₁ + weakChargeHeatEnergy hn h T g₂ -
        2 * (weakChargeMixed h g₁ J₁ + weakChargeMixed h g₂ J₂) +
        ⟪f₁, roundHeatL2Primitive hn ht.le f₁⟫_ℝ +
        ⟪f₂, roundHeatL2Primitive hn ht.le f₂⟫_ℝ -
          t * ((lpMean (round n) f₁)^2 + (lpMean (round n) f₂)^2) := by
  let g₁ := Complex.reCLM.compLp G
  let g₂ := Complex.imCLM.compLp G
  have h₁ := weak_angular_energy_identity hn h ht g₁
  have h₂ := weak_angular_energy_identity hn h ht g₂
  dsimp only at h₁ h₂ ⊢
  change weakChargeAngular hn h (Real.toNNReal t) g₁ +
    weakChargeAngular hn h (Real.toNNReal t) g₂ = _
  rw [h₁,h₂]
  ring

end YauGap.Geometry
