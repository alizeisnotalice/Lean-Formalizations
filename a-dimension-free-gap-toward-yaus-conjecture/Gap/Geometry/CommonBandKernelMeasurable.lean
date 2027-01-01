module

public import Gap.Core.Transport.Local
public import Gap.Moving.ActualBandJointMeasure
public import Gap.Endpoint.CommonLawMassBudget

/-! # True joint Borel heat for the moving common-band restriction -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Endpoint YauGap.Moving YauGap.Transport
open scoped ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem positiveKernel_moving_band_measurable (hn : 0 < n)
    {v : ℝ → Amb n → ℝ} (hv : Measurable (Function.uncurry v))
    (μ : Measure (Amb n)) [IsFiniteMeasure μ] (a b : ℝ) :
    Measurable (fun q : ℝ × ℝ × Amb n =>
      ∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂μ.restrict {y | a ≤ v q.1 y ∧ v q.1 y ≤ b}) := by
  let V (q : (ℝ × ℝ × Amb n) × Amb n) := v q.1.1 q.2
  let E := {q | a ≤ V q ∧ V q ≤ b}
  let K (q : (ℝ × ℝ × Amb n) × Amb n) := positiveKernel n (q.1.2.1,q.1.2.2,q.2)
  have hX : Measurable (fun q : (ℝ × ℝ × Amb n) × Amb n => (q.1.1,q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hV : Measurable V := hv.comp hX
  have hE : MeasurableSet E := (measurableSet_le measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hK : Measurable K := by
    change Measurable (positiveKernel n ∘ fun q : (ℝ × ℝ × Amb n) × Amb n => (q.1.2.1,q.1.2.2,q.2))
    exact (positiveKernel_measurable hn).comp (by fun_prop)
  have he (q : ℝ × ℝ × Amb n) :
      (∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂μ.restrict {y | a ≤ v q.1 y ∧ v q.1 y ≤ b}) =
        ∫⁻ y,E.indicator K (q,y) ∂μ := by
    have hq : Measurable (v q.1) := hv.comp (measurable_const.prodMk measurable_id)
    let S := {y | a ≤ v q.1 y ∧ v q.1 y ≤ b}
    have hS : MeasurableSet S := (measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const)
    change (∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂μ.restrict S) = _
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,indicator_of_mem (show (q,y) ∈ E from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show (q,y) ∉ E from hy)]
  have hm : Measurable (fun q : ℝ × ℝ × Amb n => ∫⁻ y,E.indicator K (q,y) ∂μ) :=
    (hK.indicator hE).lintegral_prod_right' (ν := μ)
  exact (funext he).symm ▸ hm

theorem commonBand_positiveKernel_measurable (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 ≤ s) (c C : ℝ) :
    Measurable (fun q : ℝ × ℝ × Amb n =>
      ∫⁻ y,positiveKernel n (q.2.1,q.2.2,y) ∂S.law.restrict (centralBand c C s S.scale q.1)) := by
  let : IsFiniteMeasure S.law := ⟨by
    exact (S.law_mass_sq_budget hs).trans_lt ENNReal.ofReal_lt_top⟩
  exact positiveKernel_moving_band_measurable hn (S.scale_joint_measurable hs) S.law (c*s) (C*s)

end YauGap.Geometry
