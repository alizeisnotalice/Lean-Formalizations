module

public import Gap.Endpoint.Activation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

/-- The bounded-overlap conversion in (P:12) and (P:21). The exceptional set
is measured once in the gradient law. Uniform pointwise overlap controls the
entire list and time integral of the squared coefficient errors. -/
theorem weighted_coefficient_error_of_bad_set {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν]
    (indices : Finset ι) (time : Measure ℝ) [SFinite time] (weight error : ι → ℝ → Ω → ℝ≥0∞)
    {bad : Set Ω} (hbad : MeasurableSet bad) {overlap large small : ℝ≥0∞}
    (hw : ∀ i ∈ indices, Measurable (Function.uncurry (weight i)))
    (hLarge : ∀ i ∈ indices, ∀ t x, weight i t x ≠ 0 → error i t x ≤ large)
    (hSmall : ∀ i ∈ indices, ∀ t x, weight i t x ≠ 0 → x ∉ bad → error i t x ≤ small)
    (hOver : ∀ᵐ x ∂ν, ∑ i ∈ indices, ∫⁻ t, weight i t x ∂time ≤ overlap) :
    (∑ i ∈ indices, ∫⁻ t, ∫⁻ x, weight i t x * error i t x ∂ν ∂time) ≤
      overlap * (large * ν bad + small * ν badᶜ) := by
  classical
  let bound := fun x => if x ∈ bad then large else small
  have hBoundExpr : bound =
      bad.indicator (fun _ => large) + badᶜ.indicator (fun _ => small) := by
    funext x
    by_cases hx : x ∈ bad <;> simp [bound, hx]
  have hbound : Measurable bound := by
    rw [hBoundExpr]
    exact (measurable_const.indicator hbad).add (measurable_const.indicator hbad.compl)
  have hswap (i : ι) (hi : i ∈ indices) :
      (∫⁻ t, ∫⁻ x, weight i t x * error i t x ∂ν ∂time) ≤
        ∫⁻ x, bound x * (∫⁻ t, weight i t x ∂time) ∂ν := by
    have hProduct :
        Measurable (Function.uncurry (fun t x => bound x * weight i t x)) :=
      (hbound.comp measurable_snd).mul (hw i hi)
    calc
      (∫⁻ t, ∫⁻ x, weight i t x * error i t x ∂ν ∂time) ≤
          ∫⁻ t, ∫⁻ x, bound x * weight i t x ∂ν ∂time := by
        apply lintegral_mono
        intro t
        apply lintegral_mono
        intro x
        change weight i t x * error i t x ≤ bound x * weight i t x
        by_cases hz : weight i t x = 0
        · simp [hz]
        · rw [mul_comm (bound x) _]
          refine mul_le_mul' le_rfl ?_
          by_cases hx : x ∈ bad
          · simpa [bound, hx] using hLarge i hi t x hz
          · simpa [bound, hx] using hSmall i hi t x hz hx
      _ = ∫⁻ x, bound x * (∫⁻ t, weight i t x ∂time) ∂ν := by
        rw [lintegral_lintegral_swap hProduct.aemeasurable]
        apply lintegral_congr
        intro x
        have hFixed : Measurable (fun t => weight i t x) :=
          (hw i hi).comp (measurable_id.prodMk (measurable_const (a := x)))
        exact lintegral_const_mul _ hFixed
  have hsumMeas (i : ι) (hi : i ∈ indices) :
      Measurable (fun x => bound x * (∫⁻ t, weight i t x ∂time)) :=
    hbound.mul (hw i hi).lintegral_prod_left
  have hsplit : (∫⁻ x, bound x ∂ν) = large * ν bad + small * ν badᶜ := by
    rw [hBoundExpr]
    simp only [Pi.add_apply]
    rw [lintegral_add_left (measurable_const.indicator hbad),
      lintegral_indicator_const hbad, lintegral_indicator_const hbad.compl]
  calc
    (∑ i ∈ indices, ∫⁻ t, ∫⁻ x, weight i t x * error i t x ∂ν ∂time) ≤
        ∑ i ∈ indices, ∫⁻ x, bound x * (∫⁻ t, weight i t x ∂time) ∂ν :=
      Finset.sum_le_sum hswap
    _ = ∫⁻ x, bound x * (∑ i ∈ indices, ∫⁻ t, weight i t x ∂time) ∂ν := by
      rw [← lintegral_finsetSum indices hsumMeas]
      simp_rw [Finset.mul_sum]
    _ ≤ ∫⁻ x, overlap * bound x ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hOver] with x hx
      rw [mul_comm overlap]
      exact mul_le_mul' le_rfl hx
    _ = overlap * (large * ν bad + small * ν badᶜ) := by
      rw [lintegral_const_mul _ hbound, hsplit]

end YauGap.Endpoint
