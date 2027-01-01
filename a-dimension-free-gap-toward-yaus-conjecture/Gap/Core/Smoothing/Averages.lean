module
public import Gap.Core.Smoothing.Parameters

/-! # Fubini for an averaged density paired with a variable linear test -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace YauGap.Smoothing

section
variable {α β X Y F Z : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : α → X} {q : β → Y}

theorem paired_average [MeasurableSpace Z] {σ : Measure Z} [IsFiniteMeasure σ]
    (hp : CompactParam μ p) (hq : CompactParam ν q) (hz : CompactParam σ (fun z => z))
    {G : Z → X × Y → F} (hg : Continuous (Function.uncurry G))
    {f : Z → F →L[ℝ] ℝ} (hf : Continuous f) :
    (∫ z, f z (∫ t, G z (p t.1, q t.2) ∂μ.prod ν) ∂σ) =
      ∫ a, ∫ z, ∫ b, f z (G z (p a, q b)) ∂ν ∂σ ∂μ := by
  let L : (Z × X) → Y → ℝ := fun t y => f t.1 (G t.1 (t.2,y))
  have hL : Continuous (Function.uncurry L) :=
    (hf.comp continuous_fst.fst).clm_apply (hg.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have hl : Continuous (fun t => ∫ b, L t (q b) ∂ν) := hq.continuous_integral hL
  have hpq := hp.prod hq
  calc
    _ = ∫ z, ∫ a, ∫ b, f z (G z (p a, q b)) ∂ν ∂μ ∂σ := by
      apply integral_congr_ae
      filter_upwards with z
      have hc : Continuous (G z) := hg.comp (continuous_const.prodMk continuous_id)
      have hi := hpq.integrable hc
      rw [← (f z).integral_comp_comm hi, integral_prod _ ((f z).integrable_comp hi)]
    _ = _ := integral_integral_swap ((hz.prod hp).integrable hl)

end

variable {α β X Y : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace X] [TopologicalSpace Y]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : α → X} {q : β → Y}

theorem swapped_average {φ : Y → ℝ} (hp : CompactParam μ p) (hq : CompactParam ν q)
    {G : X → Y → ℝ} (hg : Continuous (Function.uncurry G)) (hφ : Continuous φ) :
    (∫ a, ∫ b, φ (q b) * G (p a) (q b) ∂ν ∂μ) =
      ∫ b, φ (q b) * (∫ a, G (p a) (q b) ∂μ) ∂ν := by
  have hi := (hp.prod hq).integrable ((hφ.comp continuous_snd).mul hg)
  rw [integral_integral_swap hi]
  simp only [integral_const_mul]

end YauGap.Smoothing
