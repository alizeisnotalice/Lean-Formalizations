module

public import Gap.Recovery.RecoveryGradientListLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryGradientBandBudgetWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

theorem recoveryAmplitudeDensity_set_lintegral {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hρ : Continuous ρ) (hb : Continuous b) (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ ρ x)
    {s : ℝ} (hs : 0 < s) (c C : ℝ) {D : Set (Amb n)} (hD : MeasurableSet D) :
    let J := {x | f x ∈ Icc (c/2) (2*C)} ∩ D
    (∫⁻ x in D, recoveryAmplitudeDensity f ρ b s c C x ∂round n) =
      (∫⁻ x in J,ENNReal.ofReal (s*‖gradS f x‖^2) ∂round n) +
      ∫⁻ x in J,ENNReal.ofReal |b x| ∂weighted ρ := by
  let W := {x | f x ∈ Icc (c/2) (2*C)}
  let δ := D.indicator (fun _ : Amb n => (1:ℝ≥0∞))
  have hW : MeasurableSet W := measurableSet_Icc.preimage hf.continuous.measurable
  have hδ : Measurable δ := measurable_const.indicator hD
  have hI (F : Amb n → ℝ≥0∞) : (fun x => δ x*F x) = D.indicator F := by
    funext x
    by_cases hx : x ∈ D <;> simp [δ,hx]
  have h := recoveryAmplitudeDensity_lintegral hf hρ hb hρ₀ hs c C hδ
  change (∫⁻ x,δ x*recoveryAmplitudeDensity f ρ b s c C x ∂round n) =
    (∫⁻ x in W,δ x*ENNReal.ofReal (s*‖gradS f x‖^2) ∂round n) +
      ∫⁻ x in W,δ x*ENNReal.ofReal |b x| ∂weighted ρ at h
  simp_rw [hI,lintegral_indicator hD,Measure.restrict_restrict hD,inter_comm D W] at h
  exact h

/-- At every fixed averaging interval the amplitude-window heat error
is bounded by (M:24) and (M:6), with no reverse comparison to the
starting measure. Here g is the common logarithmic scale coordinate. -/
theorem RecoveryGradientList.errorAverage_from_heat_bands (hn : 0 < n) (L : RecoveryGradientList n ι)
    (hρ₀ : ∀ᵐ x ∂round n, 0 ≤ L.ρ x) (c C : ℝ) {h : ℝ} (hh : 0 < h)
    {g : ℝ × Amb n → ℝ} (hg : Measurable g)
    {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) {B : ℝ≥0∞}
    (hMass : ∀ j : ℤ,
      recoveryBracket L.indices L.weight L.T (fun i t =>
        let J := {x | L.f i x ∈ Icc (c/2) (2*C)} ∩ logarithmicDyadicBands (fun x => g (t,x)) j
        (∫⁻ x in J,ENNReal.ofReal (L.s*‖gradS (L.f i) x‖^2) ∂round n) +
          ∫⁻ x in J,ENNReal.ofReal |L.b i x| ∂weighted L.ρ) ≤ B)
    (hDensity : ∀ j : ℤ, ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,
      ∀ r ∈ Ioc h (2*h), ∀ᵐ x ∂round n, x ∈ logarithmicDyadicBands (fun x => g (t,x)) j →
        (∫ y,kernel n (r*t) y x ∂L.patch i t) ≤
          D*(L.s/t)*(t/(r*t))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)) :
    L.errorAverage c C h ≤
      ENNReal.ofReal (D*(h⁻¹)^(51/100 : ℝ)*(∑' j : ℤ,Real.exp (-a*(j:ℝ)^2)))*B := by
  let X := ι × (ℝ × (ℝ × Amb n))
  let ν := recoveryBracketAreaLaw L.indices L.weight L.T h (round n)
  let α := recoveryAverageLaw h
  let _ : IsProbabilityMeasure α := recoveryAverageLaw_probability hh
  let x := fun p : X => p.2.2.2
  let t := fun p : X => p.2.1
  let r := fun p : X => p.2.2.1
  let γ := fun p : X => g (t p,x p)
  let A := fun p : X => recoveryAmplitudeDensity (L.f p.1) L.ρ (L.b p.1) L.s c C (x p)
  let law := fun p : X => L.patch p.1 (t p)
  let Q := fun p : X => ∫ y,kernel n (r p*t p) y (x p) ∂law p
  have hγ : Measurable γ := hg.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have hAt (i : ι) : Measurable (recoveryAmplitudeDensity (L.f i) L.ρ (L.b i) L.s c C) :=
    ((displacementRangeError_measurable (L.f_smooth i) L.density_continuous (L.b_continuous i) L.s c C).const_mul L.s).ennreal_ofReal
  have hA : Measurable A := measurable_from_prod_countable_right fun i => (hAt i).comp measurable_snd.snd
  have hQ : Measurable Q :=
    measurable_from_prod_countable_right fun i =>
      recoveryPatchLaw_density_measurable (weighted L.ρ) (L.a_measurable i)
  have hα : ∀ᵐ r ∂α, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  have hν_t : ∀ᵐ p ∂ν, 0 < t p :=
    recoveryBracketAreaLaw_ae _ _ _ _ _ (measurableSet_lt measurable_const measurable_snd.fst)
      (fun i hi => (logTime_ae_pos L.T).mono fun _ ht => ae_of_all _ fun _ => ae_of_all _ fun _ => ht)
  have hν_r : ∀ᵐ p ∂ν, r p ∈ Ioc h (2*h) :=
    recoveryBracketAreaLaw_ae _ _ _ _ _ (measurableSet_Ioc.preimage measurable_snd.snd.fst)
      (fun i hi => ae_of_all _ fun _ => hα.mono fun _ hr => ae_of_all _ fun _ => hr)
  have hBand (j : ℤ) : (∫⁻ p in logarithmicDyadicBands γ j,A p ∂ν) ≤ B := by
    have hZ := logarithmicDyadicBands_measurable hγ j
    rw [← lintegral_indicator hZ,recoveryBracketAreaLaw_lintegral _ _ _ _ _ (hA.indicator hZ)]
    refine (le_of_eq ?_).trans (hMass j)
    unfold recoveryBracketArea
    apply congrArg (recoveryBracket L.indices L.weight L.T)
    funext i u
    have hB := logarithmicDyadicBands_measurable (hg.comp (measurable_const.prodMk measurable_id)) j (g := fun z => g (u,z))
    have hslice (v : ℝ) : (fun z => (logarithmicDyadicBands γ j).indicator A (i,u,v,z)) =
        (logarithmicDyadicBands (fun z => g (u,z)) j).indicator (recoveryAmplitudeDensity (L.f i) L.ρ (L.b i) L.s c C) := by
      funext z
      rfl
    simp_rw [hslice,lintegral_indicator hB]
    change (∫⁻ v, (∫⁻ z in logarithmicDyadicBands (fun z => g (u,z)) j,
        recoveryAmplitudeDensity (L.f i) L.ρ (L.b i) L.s c C z ∂round n) ∂α) = _
    rw [lintegral_const,IsProbabilityMeasure.measure_univ,mul_one]
    exact recoveryAmplitudeDensity_set_lintegral (L.f_smooth i) L.density_continuous
      (L.b_continuous i) hρ₀ L.scale_pos c C hB
  have hForward (j : ℤ) : ∀ᵐ p ∂ν.restrict (logarithmicDyadicBands γ j),
      Q p ≤ D*(L.s/t p)*(t p/(r p*t p))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2) := by
    have hm : MeasurableSet {p : X | Q p ≤
        D*(L.s/t p)*(t p/(r p*t p))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)} :=
      measurableSet_le hQ ((((measurable_const.div measurable_snd.fst).const_mul D).mul
        ((measurable_snd.fst.div (measurable_snd.snd.fst.mul measurable_snd.fst)).pow_const _)).mul_const _)
    have h := recoveryBracketAreaLaw_ae L.indices L.weight L.T h (round n)
      ((logarithmicDyadicBands_measurable hγ j).compl.union hm)
      (P := fun p => p ∉ logarithmicDyadicBands γ j ∨ Q p ≤
        D*(L.s/t p)*(t p/(r p*t p))^(51/100 : ℝ)*Real.exp (-a*(j:ℝ)^2)) ?_
    · filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (logarithmicDyadicBands_measurable hγ j)] with p hp hz
      exact hp.resolve_left (not_not_intro hz)
    · intro i hi
      filter_upwards [hDensity j i hi] with u hu
      filter_upwards [hα] with v hv
      filter_upwards [hu v hv] with z hz
      exact or_iff_not_imp_left.mpr (fun h => hz (not_not.mp h))
  have hBound := recovery_error_from_variable_fraction_heat_bands ν hγ
    (position := x) (law := law) (t := t) (s := fun _ => L.s)
    hν_t (ae_of_all _ fun _ => L.scale_pos) hh hν_r ha hD hA hBand hForward
  have hFR : Measurable (fun p : X => ENNReal.ofReal (t p/L.s*Q p)*A p) :=
    ((((measurable_snd.fst.div_const L.s).mul hQ).ennreal_ofReal).mul hA)
  change (∫⁻ p, ENNReal.ofReal (t p/L.s*Q p)*A p
    ∂recoveryBracketAreaLaw L.indices L.weight L.T h (round n)) ≤ _ at hBound
  rw [recoveryBracketAreaLaw_lintegral _ _ _ _ _ hFR] at hBound
  refine (le_of_eq ?_).trans hBound
  unfold RecoveryGradientList.errorAverage recoveryBracketArea
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply lintegral_congr_ae
  filter_upwards [logTime_ae_pos L.T] with u hu
  apply lintegral_congr_ae
  filter_upwards [hα] with v hv
  let _ : IsFiniteMeasure (L.patch i u) := L.patch_finite i u
  exact recoveryRangeError_forward hn (L.patch i u) (L.patch_support i u)
    (L.f_smooth i) L.density_continuous (L.b_continuous i) L.scale_pos hu (hh.trans hv.1) c C

end YauGap.Recovery
