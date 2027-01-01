module

public import Gap.Recovery.RecoveryPairFraction

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Endpoint
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- A time-dependent physical activation law relative to the stress
measure. The real-valued density may be a Borel representative. -/
def recoveryPatchLaw (τ : Measure (Amb n)) (a : ℝ × Amb n → ℝ) (t : ℝ) :
    Measure (Amb n) :=
  τ.withDensity fun y => ENNReal.ofReal (a (t,y))

theorem recoveryPatchLaw_mass_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a) :
    Measurable (fun t => (recoveryPatchLaw τ a t) univ) := by
  unfold recoveryPatchLaw
  simp_rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact ha.ennreal_ofReal.lintegral_prod_right'

/-- Joint log-time and fraction measurability of the actual heat
observation bracket for any Borel pair test. -/
theorem recoveryPatchLaw_observed_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a)
    {F : (ℝ × ℝ) × (Amb n × Amb n) → ℝ} (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ =>
      observedPairProfile (recoveryPatchLaw τ a p.1) p.1 (fun y x => F (p,y,x)) p.2) := by
  let H := fun z : ((ℝ × ℝ) × Amb n) × Amb n =>
    kernel n (z.1.1.2*z.1.1.1) z.1.2 z.2*F (z.1.1,z.1.2,z.2)
  have hH : Measurable H :=
    ((measurable_round_kernel n).comp
      ((measurable_fst.fst.snd.mul measurable_fst.fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd))).mul
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  let J := fun z : (ℝ × ℝ) × Amb n =>
    (ENNReal.ofReal (a (z.1.1,z.2))).toReal*(∫ x,H (z,x) ∂round n)
  have hJ : Measurable J :=
    (((ha.comp (measurable_fst.fst.prodMk measurable_snd)).ennreal_ofReal).ennreal_toReal).mul
      hH.stronglyMeasurable.integral_prod_right'.measurable
  have hJi : Measurable (fun p => ∫ y,J (p,y) ∂τ) :=
    hJ.stronglyMeasurable.integral_prod_right'.measurable
  convert hJi using 1
  funext p
  unfold observedPairProfile recoveryPatchLaw
  have hslice : Measurable (fun y => ENNReal.ofReal (a (p.1,y))) :=
    (ha.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hslice
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem recoveryPatchLaw_gradient_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (η : ℝ) :
    Measurable (fun p : ℝ × ℝ => observedGradientTail (recoveryPatchLaw τ a p.1) f p.1 η p.2) :=
  recoveryPatchLaw_observed_measurable τ ha
    (F := fun z => largeGradientIndicator z.1.1 η f z.2.2)
    (measurable_const.indicator (measurableSet_lt measurable_const
      ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).mul
        ((contDiff_gradS hf).continuous.norm.measurable.comp measurable_snd.snd))))

theorem recoveryPatchLaw_displacement_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a)
    {f : Amb n → ℝ} (hf : Continuous f) (d : ℝ) :
    Measurable (fun p : ℝ × ℝ => observedDisplacementTail (recoveryPatchLaw τ a p.1) f p.1 d p.2) :=
  recoveryPatchLaw_observed_measurable τ ha
    ((largeDisplacementIndicator_uncurry_measurable hf d).comp measurable_snd)

theorem recoveryPatchLaw_rangeError_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a)
    {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hρ : Continuous ρ) (hb : Continuous b)
    (s c C : ℝ) :
    Measurable (fun p : ℝ × ℝ => observedPairProfile (recoveryPatchLaw τ a p.1) p.1
      (fun _ => displacementRangeError f ρ b s c C) p.2) :=
  recoveryPatchLaw_observed_measurable τ ha
    ((displacementRangeError_measurable hf hρ hb s c C).comp measurable_snd.snd)

/-- Forward physical kernel density of the same time-dependent patch law. -/
theorem recoveryPatchLaw_density_measurable (τ : Measure (Amb n)) [SFinite τ]
    {a : ℝ × Amb n → ℝ} (ha : Measurable a) :
    Measurable (fun p : ℝ × (ℝ × Amb n) =>
      ∫ y,kernel n (p.2.1*p.1) y p.2.2 ∂recoveryPatchLaw τ a p.1) := by
  let J := fun z : (ℝ × (ℝ × Amb n)) × Amb n =>
    (ENNReal.ofReal (a (z.1.1,z.2))).toReal*kernel n (z.1.2.1*z.1.1) z.2 z.1.2.2
  have hJ : Measurable J :=
    (((ha.comp (measurable_fst.fst.prodMk measurable_snd)).ennreal_ofReal).ennreal_toReal).mul
      ((measurable_round_kernel n).comp
        ((measurable_fst.snd.fst.mul measurable_fst.fst).prodMk
          (measurable_snd.prodMk measurable_fst.snd.snd)))
  have hJi : Measurable (fun p => ∫ y,J (p,y) ∂τ) :=
    hJ.stronglyMeasurable.integral_prod_right'.measurable
  convert hJi using 1
  funext p
  unfold recoveryPatchLaw
  have hslice : Measurable (fun y => ENNReal.ofReal (a (p.1,y))) :=
    (ha.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hslice
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rfl

end YauGap.Recovery
