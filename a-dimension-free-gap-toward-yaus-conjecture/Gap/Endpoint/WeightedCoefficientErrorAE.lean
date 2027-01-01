module

public import Gap.Endpoint.CoefficientApproximation

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

/-- The overlap estimate for representatives defined almost everywhere
on the physical gradient law. A single null set covers every time slice
and every retained label. -/
theorem weighted_coefficient_error_of_bad_set_ae {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν]
    (indices : Finset ι) (time : Measure ℝ) [SFinite time] (weight error : ι → ℝ → Ω → ℝ≥0∞)
    {bad : Set Ω} (hbad : MeasurableSet bad) {overlap large small : ℝ≥0∞}
    (hw : ∀ i ∈ indices, Measurable (Function.uncurry (weight i)))
    (hLarge : ∀ᵐ x ∂ν, ∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ large)
    (hSmall : ∀ᵐ x ∂ν, x ∉ bad →
      ∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ small)
    (hOver : ∀ᵐ x ∂ν, ∑ i ∈ indices, ∫⁻ t, weight i t x ∂time ≤ overlap) :
    (∑ i ∈ indices, ∫⁻ t, ∫⁻ x, weight i t x * error i t x ∂ν ∂time) ≤
      overlap * (large * ν bad + small * ν badᶜ) := by
  classical
  let fail := {x | ¬ (∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ large) ∨
    ¬ (x ∉ bad → ∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ small)}
  have hFail : ν fail = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hLarge,hSmall] with _ hx hy
    exact not_or_intro (not_not_intro hx) (not_not_intro hy)
  obtain ⟨null,hnull,hNullM,hNull⟩ := exists_measurable_superset_of_null hFail
  let er i t x := if x ∈ null then 0 else error i t x
  have hEq : ∀ i t, (∫⁻ x, weight i t x * error i t x ∂ν) =
      ∫⁻ x, weight i t x * er i t x ∂ν := by
    intro i t
    apply lintegral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with x hx
    simp only [er,ite_eq_right hx]
  simp_rw [hEq]
  apply weighted_coefficient_error_of_bad_set ν indices time weight er hbad hw ?_ ?_ hOver
  · intro i hi t x hx
    by_cases hn : x ∈ null
    · simp [er,hn]
    · have hh : x ∉ fail := fun hf => hn (hnull hf)
      have hl : ∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ large := by
        by_contra h
        exact hh (Or.inl h)
      simpa only [er,ite_eq_right hn] using hl i hi t hx
  · intro i hi t x hx hxB
    by_cases hn : x ∈ null
    · simp [er,hn]
    · have hh : x ∉ fail := fun hf => hn (hnull hf)
      have hs : x ∉ bad → ∀ i ∈ indices, ∀ t, weight i t x ≠ 0 → error i t x ≤ small := by
        by_contra h
        exact hh (Or.inr h)
      simpa only [er,ite_eq_right hn] using hs hxB i hi t hx

end YauGap.Endpoint
