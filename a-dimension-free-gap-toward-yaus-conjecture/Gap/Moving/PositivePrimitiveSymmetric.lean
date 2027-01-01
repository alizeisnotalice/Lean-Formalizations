module

public import Gap.Moving.PositiveStressPrimitive

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace YauGap.Moving

/-- Symmetry of the exact moving primitive as a bilinear positive kernel. -/
theorem positiveStressPrimitive_pair_symm {n : ℕ} (hn : 0 < n)
    {μ ν : Measure (Amb n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, positiveStressPrimitive ν t x ∂μ) =
      ∫⁻ y, positiveStressPrimitive μ t y ∂ν := by
  change (∫⁻ x, (∫⁻ l in Ioi (0:ℝ), ENNReal.ofReal (timeKernel t l)*
    (∫⁻ y, positiveKernel n (l,x,y) ∂ν)) ∂μ) = _
  rw [primitive_time_pairing hn ht]
  apply lintegral_congr
  intro y
  have hG : Measurable (fun l : ℝ => ∫⁻ x, positiveKernel n (l,y,x) ∂μ) :=
    ((positiveKernel_measurable hn).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
        Measurable (fun p : ℝ × Amb n => (p.1,y,p.2)))).lintegral_prod_right'
  exact movingPareto_primitive ht hG

end YauGap.Moving
