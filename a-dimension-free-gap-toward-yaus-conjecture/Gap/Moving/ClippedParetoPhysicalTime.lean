module

public import Gap.Moving.ParetoPhysicalTime

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- Exact Pareto transport with a physical heat-time restriction. -/
theorem movingPareto_physical_time_restrict {t : ℝ} (ht : 0 < t)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {S : Set ℝ} (hS : MeasurableSet S) :
    movingPareto (fun z => S.indicator F (z*t)) =
      ∫⁻ l in S ∩ Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l)*F l := by
  rw [movingPareto_physical_time ht (hF.indicator hS),← Measure.restrict_restrict hS,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro l
  by_cases hl : l ∈ S
  · rw [indicator_of_mem hl,indicator_of_mem hl]
  · rw [indicator_of_notMem hl,indicator_of_notMem hl,mul_zero]

/-- The original kept Pareto average uses the exact truncated
heat-time density of the fixed-line score. -/
theorem movingPareto_physical_time_clipped {t L : ℝ} (ht : 0 < t)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    movingPareto (fun z => if z*t ≤ L then F (z*t) else 0) =
      ∫⁻ l in Ioc t L, ENNReal.ofReal (movingHeatTimeDensity t l)*F l := by
  have hEq : (fun z => if z*t ≤ L then F (z*t) else 0) = fun z => (Iic L).indicator F (z*t) := rfl
  rw [hEq,movingPareto_physical_time_restrict ht hF measurableSet_Iic]
  have hJ : Iic L ∩ Ioi t = Ioc t L := by ext x; simp [and_comm]
  rw [hJ]

/-- The complementary Pareto range becomes precisely the physical
heat-time tail above the cutoff. -/
theorem movingPareto_physical_time_tail {t L : ℝ} (ht : 0 < t) (htL : t ≤ L)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    movingPareto (fun z => if L < z*t then F (z*t) else 0) =
      ∫⁻ l in Ioi L, ENNReal.ofReal (movingHeatTimeDensity t l)*F l := by
  have hEq : (fun z => if L < z*t then F (z*t) else 0) = fun z => (Ioi L).indicator F (z*t) := rfl
  rw [hEq,movingPareto_physical_time_restrict ht hF measurableSet_Ioi,
    inter_eq_left.mpr (fun _ h => htL.trans_lt h)]

end YauGap.Moving
