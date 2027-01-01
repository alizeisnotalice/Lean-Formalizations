module

public import Gap.Recovery.ActualRecoveryDetectorBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

theorem detectorLaw_lintegral (h : ℝ) {F : DetectorSample ι → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂L.detectorLaw h) =
      recoveryBracket L.indices L.weight L.T (fun i t => ∫⁻ r,F (i,t,r,()) ∂recoveryAverageLaw h) := by
  rw [detectorLaw,recoveryBracketAreaLaw_lintegral _ _ _ _ _ hF]
  unfold recoveryBracketArea recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro r
  exact lintegral_dirac _ _

/-- Event measure in a fixed row and at a fixed fraction of the
literal spherical heat pair law. -/
def detectorObservedEvent (u : ℝ) (B : Set (Sample n ι)) (p : DetectorSample ι) : ℝ≥0∞ :=
  heatObservationLaw (L.patch p.1 p.2.1) ((u*p.2.2.1)*p.2.1)
    ((fun x => (p.1,p.2.1,p.2.2.1,x)) ⁻¹' B)

theorem detectorObservedEvent_measurable (u : ℝ) {B : Set (Sample n ι)} (hB : MeasurableSet B) :
    Measurable (L.detectorObservedEvent u B) := by
  let X := DetectorSample ι
  let W := fun p : X × Amb n => (p.1.1,p.1.2.1,p.1.2.2.1,p.2)
  have hW : Measurable W := measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk measurable_snd))
  let F := fun p : X × Amb n => B.indicator (fun w => ENNReal.ofReal (L.forward u w)) (W p)
  have hF : Measurable F := ((L.forward_measurable u).ennreal_ofReal.indicator hB).comp hW
  have hI : Measurable (fun p : X => ∫⁻ x,F (p,x) ∂round n) := hF.lintegral_prod_right'
  convert hI using 1
  funext p
  have hm : Measurable (fun x : Amb n => (p.1,p.2.1,p.2.2.1,x)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  unfold detectorObservedEvent heatObservationLaw
  rw [withDensity_apply _ (hB.preimage hm),← lintegral_indicator (hB.preimage hm)]
  apply lintegral_congr
  intro x
  by_cases hx : (p.1,p.2.1,p.2.2.1,x) ∈ B
  · have he : x ∈ (fun x => (p.1,p.2.1,p.2.2.1,x)) ⁻¹' B := hx
    rw [indicator_of_mem he]
    change _ = B.indicator _ (p.1,p.2.1,p.2.2.1,x)
    rw [indicator_of_mem hx]
    rfl
  · have he : x ∉ (fun x => (p.1,p.2.1,p.2.2.1,x)) ⁻¹' B := hx
    rw [indicator_of_notMem he]
    change _ = B.indicator _ (p.1,p.2.1,p.2.2.1,x)
    rw [indicator_of_notMem hx]

/-- Integrating the fixed-row heat event gives exactly the forward
law already used for the recovery probabilities. -/
theorem detectorObservedEvent_lintegral (h u : ℝ) {B : Set (Sample n ι)} (hB : MeasurableSet B) :
    (∫⁻ p,L.detectorObservedEvent u B p ∂L.detectorLaw h) = L.observationLaw h u B := by
  rw [L.detectorLaw_lintegral h (L.detectorObservedEvent_measurable u hB)]
  have hF : Measurable (B.indicator (fun _ : Sample n ι => (1:ℝ≥0∞))) := measurable_const.indicator hB
  refine Eq.trans ?_ ((L.observationLaw_lintegral h u hF).symm.trans (lintegral_indicator_one hB))
  unfold recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro r
  let N := heatObservationLaw (L.patch i t) ((u*r)*t)
  let E := (fun x : Amb n => (i,t,r,x)) ⁻¹' B
  have hm : Measurable (fun x : Amb n => (i,t,r,x)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hE : MeasurableSet E := hB.preimage hm
  have he : (fun x : Amb n => B.indicator (fun _ => (1:ℝ≥0∞)) (i,t,r,x)) = E.indicator 1 := by
    funext x
    rfl
  change N E = _
  rw [he]
  exact (lintegral_indicator_one hE).symm

theorem detectorLaw_ae_time (h : ℝ) :
    ∀ᵐ p ∂L.detectorLaw h, 0 < p.2.1 ∧ p.2.2.1 ∈ Ioc h (2*h) := by
  apply recoveryBracketAreaLaw_ae L.indices L.weight L.T h (Measure.dirac ())
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_Ioc.preimage measurable_snd.snd.fst))
  intro i hi
  filter_upwards [logTime_ae_pos L.T] with t ht
  have hα : ∀ᵐ r ∂recoveryAverageLaw h, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  exact hα.mono fun r hr => ae_of_all _ fun _ => ⟨ht,hr⟩

theorem detectorObservedEvent_ne_top (hn : 0 < n) {h u : ℝ} (hh : 0 < h) (hu : 0 < u)
    (B : Set (Sample n ι)) : ∀ᵐ p ∂L.detectorLaw h, L.detectorObservedEvent u B p ≠ ⊤ := by
  filter_upwards [L.detectorLaw_ae_time h] with p hp
  let _ : IsFiniteMeasure (L.patch p.1 p.2.1) := L.patch_finite p.1 p.2.1
  have ht := mul_pos (mul_pos hu (hh.trans hp.2.1)) hp.1
  let _ : IsFiniteMeasure (heatObservationLaw (L.patch p.1 p.2.1) ((u*p.2.2.1)*p.2.1)) :=
    heatObservationLaw_finite hn (L.patch p.1 p.2.1) (L.patch_support p.1 p.2.1) ht
  exact measure_ne_top _ _

end RecoveryGradientList

end YauGap.Recovery
