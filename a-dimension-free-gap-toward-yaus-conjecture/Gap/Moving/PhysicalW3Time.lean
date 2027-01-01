module

public import Gap.Moving.SingleWeightBounds
public import Gap.Core.Comparison.LogTime

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace YauGap.Moving

/-- Translate the three positive terms of (W3) into the physical
measure (dt/t) while retaining the original moving spatial law. -/
theorem singleWeightW3_eq_physical {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (W : Amb n → ℝ) (σ : Measure (Amb n))
    (v : ℝ → Amb n → ℝ) (s c C T : ℝ) (hT : 0 < T) :
    let Ω t := centralBand c C s v t
    let E t x := (movingPrimitiveEnergy A v t x+⟪A x (gradS (v t) x),gradS (v t) x⟫_ℝ)/s
    let I t z := RoundNormal.angularI n hn ρ A (z*t) (((Ω t).indicator W) ∘ radial n) (W ∘ radial n)
    let J t z := RoundNormal.angularIHat n hn ρ A (z*t) (((Ω t).indicator W) ∘ radial n) (W ∘ radial n)
    singleWeightW3 (ρ := ρ) (A := A) hn W σ v s c C T =
      (∫⁻ t,∫⁻ x,ENNReal.ofReal (E t x) ∂σ.restrict (Ω t) ∂YauGap.Endpoint.logTime T)+
      (∫⁻ t,movingPareto (fun z => ENNReal.ofReal (I t z)) ∂YauGap.Endpoint.logTime T)+
      (∫⁻ t,movingPareto (fun z => ENNReal.ofReal (J t z)) ∂YauGap.Endpoint.logTime T) := by
  intro Ω E I J
  rw [Comparison.logTime_formula hT (fun t => ∫⁻ x,ENNReal.ofReal (E t x) ∂σ.restrict (Ω t)),
    Comparison.logTime_formula hT (fun t => movingPareto (fun z => ENNReal.ofReal (I t z))),
    Comparison.logTime_formula hT (fun t => movingPareto (fun z => ENNReal.ofReal (J t z)))]
  rfl

end YauGap.Moving
