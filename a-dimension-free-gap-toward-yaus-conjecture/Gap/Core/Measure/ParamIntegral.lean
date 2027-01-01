module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of a primitive with varying endpoint -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Interval
namespace YauGap

theorem measurable_primitive {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → ℝ → E} {L : X → ℝ}
    (hF : StronglyMeasurable (Function.uncurry F)) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) :
    StronglyMeasurable (fun x => ∫ t in 0..L x, F x t) := by
  let A := {q : X × ℝ | 0 < q.2 ∧ q.2 ≤ L q.1}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hL.comp measurable_fst))
  have he : (fun x => ∫ t in 0..L x, F x t) =
      fun x => ∫ t, A.indicator (Function.uncurry F) (x,t) := by
    funext x
    rw [intervalIntegral.integral_of_le (h0 x),← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioc 0 (L x)
    · rw [indicator_of_mem ht, indicator_of_mem (show (x,t) ∈ A from ht)]
      rfl
    · rw [indicator_of_notMem ht, indicator_of_notMem (show (x,t) ∉ A from ht)]
  rw [he]
  exact (hF.indicator hA).integral_prod_right'

end YauGap
