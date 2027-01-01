module

public import Gap.Moving.HeatErrorMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

/-- Represent a continuous positive heat moment by a positive integral
with a globally measurable integrand, allowing the exact exchange of
the time and space integrations. -/
theorem compact_heat_moment_exchange {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hS : IsCompact S) (hS' : IsClosed S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) {a b : ℝ} {F : ℝ → X → ℝ}
    (hF : ContinuousOn (uncurry F) (Icc a b ×ˢ S))
    (hF₀ : ∀ l ∈ Ioc a b, ∀ x ∈ S, 0 ≤ F l x) :
    ∃ K : ℝ × X → ℝ≥0∞, Measurable K ∧
      (∀ x ∈ S, ENNReal.ofReal (∫ l in Ioc a b, F l x) = ∫⁻ l in Ioc a b, K (l,x)) ∧
      (∀ l ∈ Ioc a b, (∫⁻ x, K (l,x) ∂μ) = ENNReal.ofReal (∫ x, F l x ∂μ)) ∧
      (∫⁻ x, ENNReal.ofReal (∫ l in Ioc a b, F l x) ∂μ) =
        ∫⁻ l in Ioc a b, ENNReal.ofReal (∫ x, F l x ∂μ) := by
  classical
  let D := Icc a b ×ˢ S
  let J := Ioc a b
  let K := ENNReal.ofReal ∘ D.piecewise (uncurry F) (fun _ => 0)
  have hD : MeasurableSet D := measurableSet_Icc.prod hS'.measurableSet
  have hC : Continuous (fun _ : ℝ × X => (0:ℝ)) := continuous_const
  have hK : Measurable K := ENNReal.measurable_ofReal.comp (hF.measurable_piecewise hC.continuousOn hD)
  have hEq (l : ℝ) (hl : l ∈ J) (x : X) (hx : x ∈ S) : K (l,x) = ENNReal.ofReal (F l x) :=
    congrArg ENNReal.ofReal (piecewise_eq_of_mem D (uncurry F) (fun _ => 0) ⟨Ioc_subset_Icc_self hl,hx⟩)
  have hX (x : X) (hx : x ∈ S) :
      ENNReal.ofReal (∫ l in J, F l x) = ∫⁻ l in J, K (l,x) := by
    have hFc : ContinuousOn (fun l => F l x) (Icc a b) := hF.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hl => ⟨hl,hx⟩)
    have hFi := (hFc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hN : 0 ≤ᵐ[volume.restrict J] fun l => F l x :=
      (ae_restrict_mem measurableSet_Ioc).mono fun l hl => hF₀ l hl x hx
    rw [ofReal_integral_eq_lintegral_ofReal hFi hN]
    exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => (hEq l hl x hx).symm)
  have hL (l : ℝ) (hl : l ∈ J) : (∫⁻ x, K (l,x) ∂μ) = ENNReal.ofReal (∫ x, F l x ∂μ) := by
    have hFc : ContinuousOn (F l) S := hF.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨Ioc_subset_Icc_self hl,hx⟩)
    have hFi : Integrable (F l) μ := by
      have h := hFc.integrableOn_compact (μ := μ) hS
      rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at h
    rw [ofReal_integral_eq_lintegral_ofReal hFi (hμ.mono (hF₀ l hl))]
    exact lintegral_congr_ae (hμ.mono (hEq l hl))
  refine ⟨K,hK,hX,hL,?_⟩
  have hs : Measurable (fun r : X × ℝ => K (r.2,r.1)) := hK.comp measurable_swap
  have hEq₀ : (∫⁻ x, ENNReal.ofReal (∫ l in J, F l x) ∂μ) =
      ∫⁻ x, (∫⁻ l in J, K (l,x)) ∂μ := lintegral_congr_ae (hμ.mono hX)
  rw [hEq₀,lintegral_lintegral_swap (f := fun x l => K (l,x)) hs.aemeasurable]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hL)

/-- The whole logarithmic-time tail of a positive real power. -/
theorem log_time_power_lintegral {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    (∫⁻ w in Iic (Real.log T), ENNReal.ofReal ((Real.exp w)^a)) = ENNReal.ofReal (T^a/a) := by
  simp_rw [← Real.exp_mul, mul_comm _ a]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha _)
    (ae_of_all _ (fun _ => Real.exp_nonneg _)),integral_exp_mul_Iic ha]
  rw [mul_comm a (Real.log T),Real.exp_mul,Real.exp_log hT]

end YauGap.Moving
