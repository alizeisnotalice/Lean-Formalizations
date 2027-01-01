module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set
open scoped ENNReal

def orderedTimes : Set (ℝ × ℝ) := {t | t.1 ≤ t.2}

theorem measurableSet_orderedTimes : MeasurableSet orderedTimes :=
  measurableSet_le measurable_fst measurable_snd

/-- The time-ordering step of the annulus occupation estimate. The two
ordered integrations give an upper bound even for time measures with atoms. -/
theorem occupation_square_le_ordered (ν : Measure ℝ) [SFinite ν]
    (v : ℝ → ℝ≥0∞) (hv : Measurable v) :
    (∫⁻ r, v r ∂ν) ^ 2 ≤
      2 * ∫⁻ t, orderedTimes.indicator (fun rq => v rq.1 * v rq.2) t ∂ν.prod ν := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun rq => v rq.1 * v rq.2
  let a := orderedTimes.indicator g
  have ha : Measurable a :=
    ((hv.comp measurable_fst).mul (hv.comp measurable_snd)).indicator measurableSet_orderedTimes
  have hPoint (t : ℝ × ℝ) : g t ≤ a t + a t.swap := by
    rcases le_total t.1 t.2 with hlo | hhi
    · have ha1 : a t = g t := indicator_of_mem (show t ∈ orderedTimes from hlo) g
      rw [ha1]
      exact le_add_of_nonneg_right zero_le
    · have hm : t.swap ∈ orderedTimes := hhi
      have ha2 : a t.swap = g t := (indicator_of_mem hm g).trans (by simp [g, mul_comm])
      rw [ha2]
      exact le_add_of_nonneg_left zero_le
  have hsquare : (∫⁻ r, v r ∂ν) ^ 2 = ∫⁻ t, g t ∂ν.prod ν := by
    rw [pow_two, lintegral_prod_mul hv.aemeasurable hv.aemeasurable]
  rw [hsquare]
  calc
    _ ≤ ∫⁻ t, a t + a t.swap ∂ν.prod ν := lintegral_mono hPoint
    _ = 2 * ∫⁻ t, a t ∂ν.prod ν := by
      rw [lintegral_add_left ha]
      rw [lintegral_prod_swap]
      rw [two_mul]

/-- A two-time conditional bound implies the actual occupation second
moment estimate on path space. Here ν is the restricted time measure and
μ is the probability law of the rotating path. -/
theorem occupation_moment_of_ordered_expectation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (v : ℝ × Ω → ℝ≥0∞) (hv : Measurable v) (B : ℝ≥0∞)
    (hOrdered : ∀ r,
      (∫⁻ q, ∫⁻ p, orderedTimes.indicator (fun rq => v (rq.1, p) * v (rq.2, p))
        (r, q) ∂μ ∂ν) ≤ B * ∫⁻ p, v (r, p) ∂μ)
    (hMean : (∫⁻ r, ∫⁻ p, v (r, p) ∂μ ∂ν) ≤ B) :
    (∫⁻ p, (∫⁻ r, v (r, p) ∂ν) ^ 2 ∂μ) ≤ 2 * B ^ 2 := by
  let a := fun (rq : ℝ × ℝ) (p : Ω) =>
    orderedTimes.indicator (fun t => v (t.1, p) * v (t.2, p)) rq
  have ha : Measurable (Function.uncurry a) := by
    have h : Measurable (fun t : (ℝ × ℝ) × Ω => v (t.1.1, t.2) * v (t.1.2, t.2)) :=
      (hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hv.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    convert h.indicator (measurable_fst measurableSet_orderedTimes) using 1
    ext t
    rfl
  have haFlip : Measurable (fun t : Ω × (ℝ × ℝ) => a t.2 t.1) := ha.comp measurable_swap
  have hOuter : Measurable (fun p => ∫⁻ rq, a rq p ∂ν.prod ν) :=
    ha.lintegral_prod_left' (μ := ν.prod ν)
  have hInner : Measurable (fun rq => ∫⁻ p, a rq p ∂μ) :=
    ha.lintegral_prod_right' (ν := μ)
  calc
    _ ≤ ∫⁻ p, 2 * ∫⁻ rq, a rq p ∂ν.prod ν ∂μ :=
      lintegral_mono fun p => occupation_square_le_ordered ν (fun r => v (r,p))
        (hv.comp (measurable_id.prodMk measurable_const))
    _ = 2 * ∫⁻ r, ∫⁻ q, ∫⁻ p, a (r, q) p ∂μ ∂ν ∂ν := by
      rw [lintegral_const_mul _ hOuter,
        lintegral_lintegral_swap haFlip.aemeasurable]
      rw [lintegral_prod _ hInner.aemeasurable]
    _ ≤ 2 * ∫⁻ r, B * ∫⁻ p, v (r, p) ∂μ ∂ν :=
      mul_le_mul_right (lintegral_mono hOrdered) _
    _ ≤ _ := by
      rw [lintegral_const_mul _ (hv.lintegral_prod_right' (ν := μ)), pow_two]
      gcongr

end YauGap.Recovery
