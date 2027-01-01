module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter Function

namespace YauGap.Moving

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]

/-- A bounded Borel function on physical log time is integrable on the
full interval when it vanishes below one input-dependent finite time. -/
theorem logTime_product_integrable {a b K : ℝ} {F : ℝ × X → ℝ}
    (hF : Measurable F) (hK : 0 ≤ K)
    (h₀ : ∀ w ≤ a, ∀ x, F (w,x) = 0)
    (hB : ∀ w ≤ b, ∀ x, ‖F (w,x)‖ ≤ K) :
    Integrable F ((volume.restrict (Iic b)).prod σ) := by
  let J := Ioc a b
  let μ := (volume.restrict (Iic b)).prod σ
  let I := J ×ˢ (univ : Set X)
  have hI : MeasurableSet I := measurableSet_Ioc.prod MeasurableSet.univ
  have hFin : μ I ≠ ⊤ := by
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc]
    exact ENNReal.mul_ne_top ((measure_mono (inter_subset_left : J ∩ Iic b ⊆ J)).trans_lt
      measure_Ioc_lt_top).ne (measure_ne_top _ _)
  have hi : Integrable (I.indicator (fun _ : ℝ × X => K)) μ :=
    (integrable_indicator_iff hI).2 (integrableOn_const hFin)
  refine hi.mono' hF.aestronglyMeasurable ?_
  have hMeas : MeasurableSet {z : ℝ × X | z.1 ∈ Iic b} := measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂μ, z.1 ∈ Iic b := by
    rw [show μ = (volume.restrict (Iic b)).prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  filter_upwards [hMay] with z hz
  rcases z with ⟨w,x⟩
  by_cases h : w ≤ a
  · rw [h₀ w h x,norm_zero,indicator_of_notMem (fun h' : (w,x) ∈ I => h.not_gt h'.1.1)]
  · rw [indicator_of_mem (show (w,x) ∈ I from ⟨⟨lt_of_not_ge h,hz⟩,mem_univ x⟩)]
    exact hB w hz x

/-- Transfer a pointwise log-time inequality for weighted sample sums to
the spatial receiving law with the exact original order of integration. -/
theorem logTime_integral_transfer {a b K d : ℝ} {F G : ℝ × X → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hK : 0 ≤ K)
    (h₀ : ∀ w ≤ a, ∀ x, F (w,x) = 0 ∧ G (w,x) = 0)
    (hB : ∀ w ≤ b, ∀ x, ‖F (w,x)‖ ≤ K ∧ ‖G (w,x)‖ ≤ K)
    (hI : ∀ x, d*(∫ w in Iic b, F (w,x)) ≤ ∫ w in Iic b, G (w,x)) :
    d*(∫ w in Iic b, (∫ x, F (w,x) ∂σ)) ≤ ∫ w in Iic b, (∫ x, G (w,x) ∂σ) := by
  let μ := volume.restrict (Iic b)
  have hF' : Integrable F (μ.prod σ) := logTime_product_integrable hF hK
    (fun w hw x => (h₀ w hw x).1) (fun w hw x => (hB w hw x).1)
  have hG' : Integrable G (μ.prod σ) := logTime_product_integrable hG hK
    (fun w hw x => (h₀ w hw x).2) (fun w hw x => (hB w hw x).2)
  change d*(∫ w, (∫ x, F (w,x) ∂σ) ∂μ) ≤ ∫ w, (∫ x, G (w,x) ∂σ) ∂μ
  rw [integral_integral_swap (f := fun w x => F (w,x)) hF',
    integral_integral_swap (f := fun w x => G (w,x)) hG',← integral_const_mul]
  exact integral_mono (hF'.integral_prod_right.const_mul d) hG'.integral_prod_right hI

end YauGap.Moving
