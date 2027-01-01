module

public import Gap.Endpoint.Activation
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set
open scoped ENNReal

/-- Counting the actual finite dyadic labels, without absorbing any
amplitude factors into the support overlap. -/
def dyadicCounting (I : Finset ℕ) : Measure ℕ :=
  ∑ i ∈ I, Measure.dirac i

instance (I : Finset ℕ) : IsFiniteMeasure (dyadicCounting I) := by
  constructor
  rw [← lintegral_one,dyadicCounting,lintegral_finsetSum_measure]
  simp

/-- The time coordinate and its dyadic label in (P:24) and (10.22). -/
def dyadicLogTime (I : Finset ℕ) (T : ℝ) : Measure (ℕ × ℝ) :=
  (dyadicCounting I).prod (logTime T)

instance (I : Finset ℕ) (T : ℝ) : SigmaFinite (dyadicLogTime I T) := by
  unfold dyadicLogTime
  infer_instance

/-- Integration over the disjoint finite list is exactly the bracket
with each amplitude coefficient left inside the integrand. -/
theorem lintegral_dyadic_logTime (I : Finset ℕ) (T : ℝ)
    (f : ℕ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y,f y ∂dyadicLogTime I T) = ∑ i ∈ I,∫⁻ t,f (i,t) ∂logTime T := by
  rw [dyadicLogTime,lintegral_prod _ hf.aemeasurable,dyadicCounting,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => lintegral_dirac _ _

/-- The exact count of the active dyadic time supports. -/
theorem dyadic_logTime_apply (I : Finset ℕ) (T : ℝ) (S : Set (ℕ × ℝ))
    (hS : MeasurableSet S) :
    dyadicLogTime I T S = ∑ i ∈ I,logTime T {t | (i,t) ∈ S} := by
  rw [← lintegral_indicator_one hS,
    lintegral_dyadic_logTime I T (S.indicator 1) (measurable_const.indicator hS)]
  apply Finset.sum_congr rfl
  intro i hi
  have h : MeasurableSet {t : ℝ | (i,t) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  exact lintegral_indicator_one h

/-- Real time integration recovers the literal sum of real signed
brackets over the finite dyadic labels. -/
theorem integral_dyadic_logTime {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (I : Finset ℕ) (T : ℝ)
    (f : ℕ × ℝ → V) (hf : Integrable f (dyadicLogTime I T)) :
    (∫ y,f y ∂dyadicLogTime I T) = ∑ i ∈ I,∫ t,f (i,t) ∂logTime T := by
  change Integrable f ((dyadicCounting I).prod (logTime T)) at hf
  rw [dyadicLogTime,integral_prod f hf,dyadicCounting,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  exact Finset.sum_congr rfl fun i _ => integral_dirac _ _

/-- The dyadic log-time law is concentrated on the actual finite list
and the original strictly positive interval. -/
theorem ae_dyadic_logTime_mem (I : Finset ℕ) (T : ℝ) :
    ∀ᵐ p ∂dyadicLogTime I T, p.1 ∈ I ∧ p.2 ∈ Ioc 0 T := by
  have hI : ∀ᵐ i ∂dyadicCounting I, i ∈ I := by
    rw [dyadicCounting,ae_finsetSum_measure_iff]
    intro i hi
    simpa only [ae_dirac_eq,eventually_pure] using hi
  have hT : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  have hm : MeasurableSet {p : ℕ × ℝ | p.1 ∈ I ∧ p.2 ∈ Ioc 0 T} :=
    (I.finite_toSet.measurableSet).prod measurableSet_Ioc
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact hI.mono fun _ hi => hT.mono fun _ ht => ⟨hi,ht⟩

/-- Product-space Tonelli in the exact order of the physical bracket. -/
theorem lintegral_prod_dyadic_logTime {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (I : Finset ℕ) (T : ℝ)
    (f : X × (ℕ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂μ.prod (dyadicLogTime I T)) =
      ∑ i ∈ I,∫⁻ t,∫⁻ x,f (x,i,t) ∂μ ∂logTime T := by
  rw [lintegral_prod_symm _ hf.aemeasurable]
  exact lintegral_dyadic_logTime I T _ hf.lintegral_prod_left'

end YauGap.Endpoint
