module

public import Gap.Recovery.RecoveryGradientList

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryObservationBracketWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

theorem heatObservationLaw_mass (hn : 0 < n) (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n) {q : ℝ} (hq : 0 < q) :
    heatObservationLaw μ q univ = μ univ := by
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have h := heatObservationLaw_integral hn μ hμ hq (continuous_const (y := (1:ℝ)))
  have hOne : (∫ y, heatApply (kernel n) q (fun _ => (1:ℝ)) y ∂μ) = ∫ _ : Amb n, (1:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with y hy
    rw [heatApply,ite_eq_right hq.ne']
    simpa only [mul_one] using kernel_mass hn hq hy
  rw [hOne,integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top μ _)).1 h

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

abbrev Sample (n : ℕ) (ι : Type*) := ι × (ℝ × (ℝ × Amb n))

def forward (u : ℝ) (p : Sample n ι) : ℝ :=
  ∫ y,kernel n ((u*p.2.2.1)*p.2.1) y p.2.2.2 ∂L.patch p.1 p.2.1

theorem forward_measurable (u : ℝ) : Measurable (L.forward u) :=
  measurable_from_prod_countable_right fun i =>
    (recoveryPatchLaw_density_measurable (weighted L.ρ) (L.a_measurable i)).comp
      (measurable_fst.prodMk ((measurable_const.mul measurable_snd.fst).prodMk measurable_snd.snd))

/-- Actual post-displacement law carrying the row, log time, normalized
fraction and observed point. The heat parameter can be multiplied by
a fixed factor to account for two consecutive heat observations. -/
def observationLaw (h u : ℝ) : Measure (Sample n ι) :=
  (recoveryBracketAreaLaw L.indices L.weight L.T h (round n)).withDensity
    (fun p => ENNReal.ofReal (L.forward u p))

theorem observationLaw_lintegral (h u : ℝ) {F : Sample n ι → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂L.observationLaw h u) =
      recoveryBracket L.indices L.weight L.T (fun i t =>
        ∫⁻ r,∫⁻ x,F (i,t,r,x) ∂heatObservationLaw (L.patch i t) ((u*r)*t) ∂recoveryAverageLaw h) := by
  have hD := (L.forward_measurable u).ennreal_ofReal
  have hProd : Measurable (fun p => ENNReal.ofReal (L.forward u p)*F p) := hD.mul hF
  rw [observationLaw,lintegral_withDensity_eq_lintegral_mul _ hD hF]
  change (∫⁻ p, ENNReal.ofReal (L.forward u p)*F p ∂recoveryBracketAreaLaw L.indices L.weight L.T h (round n)) = _
  rw [recoveryBracketAreaLaw_lintegral _ _ _ _ _ hProd]
  unfold recoveryBracketArea
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro r
  have hslice : Measurable (fun x => ENNReal.ofReal (L.forward u (i,t,r,x))) := hD.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hTest : Measurable (fun x => F (i,t,r,x)) := hF.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  change _ = ∫⁻ x,F (i,t,r,x) ∂(round n).withDensity (fun x => ENNReal.ofReal (L.forward u (i,t,r,x)))
  exact (lintegral_withDensity_eq_lintegral_mul _ hslice hTest).symm

theorem observationLaw_univ (hn : 0 < n) {h u : ℝ} (hh : 0 < h) (hu : 0 < u) :
    L.observationLaw h u univ = L.mass := by
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hObs : L.observationLaw h u univ = ∫⁻ _p : Sample n ι, (1:ℝ≥0∞) ∂L.observationLaw h u :=
    lintegral_one.symm
  rw [hObs, L.observationLaw_lintegral h u (measurable_const (a := (1:ℝ≥0∞)))]
  unfold mass recoveryBracket
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos L.T] with t ht
  let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
  calc
    _ = ∫⁻ _r : ℝ,L.patch i t univ ∂α := by
      apply lintegral_congr_ae
      filter_upwards [hα] with r hr
      rw [lintegral_one, heatObservationLaw_mass hn (L.patch i t) (L.patch_support i t)
        (mul_pos (mul_pos hu (hh.trans hr.1)) ht)]
    _ = _ := by rw [lintegral_const,IsProbabilityMeasure.measure_univ (μ := α),mul_one]

/-- The actual averaged gradient exception is the mass of the literal
post-displacement event in the bracket law. -/
theorem observationLaw_gradientTail (hn : 0 < n) {h u : ℝ} (hh : 0 < h) (hu : 0 < u) (η : ℝ) :
    L.observationLaw h u {p | η < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖} =
      ∫⁻ r,L.gradient η (u*r) ∂recoveryAverageLaw h := by
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  let G := {p : Sample n ι | η < Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖}
  have hm : Measurable (fun p : Sample n ι => Real.sqrt p.2.1*‖gradS (L.f p.1) p.2.2.2‖) :=
    measurable_from_prod_countable_right fun i =>
      (Real.continuous_sqrt.measurable.comp measurable_fst).mul
        ((contDiff_gradS (L.f_smooth i)).continuous.norm.measurable.comp measurable_snd.snd)
  have hG : MeasurableSet G := measurableSet_lt measurable_const hm
  change L.observationLaw h u G = _
  have hI : Measurable (G.indicator (fun _ : Sample n ι => (1:ℝ≥0∞))) := measurable_const.indicator hG
  refine (lintegral_indicator_one hG).symm.trans ((L.observationLaw_lintegral h u hI).trans ?_)
  have hMeas (i : ι) : Measurable (fun p : ℝ × ℝ => L.gradientRow η i p.1 (u*p.2)) :=
    (L.gradientRow_measurable η i).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  have hFub := recoveryBracket_fraction_fubini L.indices L.weight L.T h
    (F := fun i t r => L.gradientRow η i t (u*r)) (fun i _ => hMeas i)
  unfold gradient
  rw [← hFub]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos L.T] with t ht
  let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
  apply lintegral_congr_ae
  filter_upwards [hα] with r hr
  let N := heatObservationLaw (L.patch i t) ((u*r)*t)
  let E := {x : Amb n | η < Real.sqrt t*‖gradS (L.f i) x‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((contDiff_gradS (L.f_smooth i)).continuous.norm.measurable.const_mul _)
  have hur := mul_pos hu (hh.trans hr.1)
  let _ : IsFiniteMeasure N := heatObservationLaw_finite hn (L.patch i t) (L.patch_support i t) (mul_pos hur ht)
  change (∫⁻ x,E.indicator (fun _ => (1:ℝ≥0∞)) x ∂N) = L.gradientRow η i t (u*r)
  refine (lintegral_indicator_one hE).trans ?_
  rw [gradientRow, observedGradientTail_eq_mass hn (L.patch i t) (L.patch_support i t)
    (L.f_smooth i) ht hur]
  exact (ENNReal.ofReal_toReal (measure_ne_top N E)).symm

end RecoveryGradientList

end YauGap.Recovery
