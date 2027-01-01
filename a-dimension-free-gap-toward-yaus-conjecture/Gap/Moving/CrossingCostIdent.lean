module

public import Gap.Moving.ActualCrossingBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace Function
open scoped Topology ENNReal InnerProductSpace

namespace YauGap.Moving

/-- The nonnegative integrand used in the Borel crossing budget is
exactly the original local stress energy of the log radius. -/
theorem centralCrossingCost_eq_log_energy {n : ℕ} {A : Amb n → End n}
    {v : ℝ → Amb n → ℝ} {c : ℝ × Amb n → ℝ}
    {t α : ℝ} {x : Amb n} {f : Amb n → ℝ}
    (ht : 0 < t) (hc : c (α,x) = t)
    (hG : gradS (Real.log ∘ Real.sqrt ∘ f) x =
      -(1/(2*t*movingScaleTimeJet v (t,x))) • movingScaleSpaceJet v (t,x)) :
    centralCrossingCost A v c (α,x) =
      ENNReal.ofReal ⟪A x (gradS (Real.log ∘ Real.sqrt ∘ f) x), gradS (Real.log ∘ Real.sqrt ∘ f) x⟫_ℝ := by
  unfold centralCrossingCost crossingLogEnergy
  rw [hc,ite_eq_left ht,hG,map_smul,real_inner_smul_left,real_inner_smul_right]
  congr 1
  let d := movingScaleTimeJet v (t,x)
  let G := movingScaleSpaceJet v (t,x)
  change ⟪A x G,G⟫_ℝ/(4*(t*d)^2) =
    -(1/(2*t*d)) * (-(1/(2*t*d)) * ⟪A x G,G⟫_ℝ)
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [ht.ne',hd]
    <;> ring

end YauGap.Moving
