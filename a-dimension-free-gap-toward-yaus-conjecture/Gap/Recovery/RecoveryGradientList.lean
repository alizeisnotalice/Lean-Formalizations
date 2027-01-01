module

public import Gap.Recovery.RecoveryMeasurablePair
public import Gap.Recovery.RecoveryGradientFraction

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

variable {n : ℕ} {ι : Type*}

local instance recoveryGradientListWeightedSFinite (ρ : Amb n → ℝ) : SFinite (weighted ρ) := by unfold weighted; infer_instance

/-- The part of a finite physical list used in the gradient step of
Proposition 9.1. The starting measures have real Borel densities with
respect to the same physical stress measure. -/
structure RecoveryGradientList (n : ℕ) (ι : Type*) where
  indices : Finset ι
  weight : ι → ℝ≥0∞
  T : ℝ
  s : ℝ
  scale_pos : 0 < s
  ρ : Amb n → ℝ
  density_continuous : Continuous ρ
  f : ι → Amb n → ℝ
  f_smooth : ∀ i, ContDiff ℝ ∞ (f i)
  b : ι → Amb n → ℝ
  b_continuous : ∀ i, Continuous (b i)
  charge : ∀ i x, ‖x‖ = Real.sqrt n → ρ x*b i x = -s*lapS (f i) x
  a : ι → ℝ × Amb n → ℝ
  a_measurable : ∀ i, Measurable (a i)
  patch_finite : ∀ i t, IsFiniteMeasure (recoveryPatchLaw (weighted ρ) (a i) t)

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

def patch (i : ι) (t : ℝ) : Measure (Amb n) := recoveryPatchLaw (weighted L.ρ) (L.a i) t

theorem patch_support (i : ι) (t : ℝ) : ∀ᵐ y ∂L.patch i t, ‖y‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((withDensity_absolutelyContinuous _ _).ae_le (round_support n))

def mass : ℝ≥0∞ := recoveryBracket L.indices L.weight L.T (fun i t => L.patch i t univ)

def gradientRow (η : ℝ) (i : ι) (t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (observedGradientTail (L.patch i t) (L.f i) t η r)

def displacementRow (d : ℝ) (i : ι) (t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (observedDisplacementTail (L.patch i t) (L.f i) t d r)

def errorRow (c C : ℝ) (i : ι) (t r : ℝ) : ℝ≥0∞ :=
  observedRangeError (L.patch i t) (L.f i) L.ρ (L.b i) L.s c C t r

theorem gradientRow_measurable (η : ℝ) (i : ι) : Measurable (Function.uncurry (L.gradientRow η i)) :=
  (recoveryPatchLaw_gradient_measurable (weighted L.ρ) (L.a_measurable i) (L.f_smooth i) η).ennreal_ofReal

theorem displacementRow_measurable (d : ℝ) (i : ι) : Measurable (Function.uncurry (L.displacementRow d i)) :=
  (recoveryPatchLaw_displacement_measurable (weighted L.ρ) (L.a_measurable i) (L.f_smooth i).continuous d).ennreal_ofReal

theorem errorRow_measurable (c C : ℝ) (i : ι) : Measurable (Function.uncurry (L.errorRow c C i)) :=
  (measurable_fst.mul (recoveryPatchLaw_rangeError_measurable (weighted L.ρ) (L.a_measurable i)
    (L.f_smooth i) L.density_continuous (L.b_continuous i) L.s c C)).ennreal_ofReal

def gradient (η r : ℝ) : ℝ≥0∞ := recoveryBracket L.indices L.weight L.T (fun i t => L.gradientRow η i t r)

def displacement (d r : ℝ) : ℝ≥0∞ := recoveryBracket L.indices L.weight L.T (fun i t => L.displacementRow d i t r)

def errorAverage (c C h : ℝ) : ℝ≥0∞ :=
  recoveryBracket L.indices L.weight L.T (fun i t => ∫⁻ r,L.errorRow c C i t r ∂recoveryAverageLaw h)

theorem displacement_measurable (d : ℝ) : Measurable (L.displacement d) := by
  unfold displacement recoveryBracket
  let _ : SigmaFinite (logTime L.T) := by unfold logTime; infer_instance
  exact Finset.measurable_sum _ fun i _ => (L.displacementRow_measurable d i).lintegral_prod_left'.const_mul _

theorem displacement_le_mass (hn : 0 < n) (d : ℝ) {r : ℝ} (hr : 0 < r) :
    L.displacement d r ≤ L.mass := by
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [logTime_ae_pos L.T] with t ht
  let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
  have h := (observedDisplacementTail_nonneg_le_mass hn (L.patch i t) (L.patch_support i t)
    (L.f_smooth i).continuous ht hr d).2
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

/-- The finite-list, true log-time split for (M:30). The bound is on
the actual scalar displacement law of the whole list. -/
theorem gradient_fraction_bound {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n → ∀ {ι : Type*} (L : RecoveryGradientList n ι),
      (∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, L.f i y ∈ Icc c C) →
      ∀ {h η : ℝ}, 0 < h → 0 < η → ∀ {d : ℝ}, d ∈ Ioo 0 (c/8) →
      (∫⁻ r,L.gradient η r ∂recoveryAverageLaw h) ≤
        (∫⁻ r,L.displacement d r ∂recoveryAverageLaw h) +
        ENNReal.ofReal (2*K*d/(h*η^2))*L.mass + ENNReal.ofReal (K*d/η^2)*L.errorAverage c C h := by
  obtain ⟨K,hK,hFinite⟩ := observedGradientTail_fraction_bound hc hC
  refine ⟨K,hK,?_⟩
  intro n hn ι L hAmp h η hh hη d hd
  have hg := recoveryBracket_fraction_fubini L.indices L.weight L.T h
    (fun i _ => L.gradientRow_measurable η i)
  have hδ := recoveryBracket_fraction_fubini L.indices L.weight L.T h
    (fun i _ => L.displacementRow_measurable d i)
  let ν := recoveryAverageLaw h
  let _ : IsProbabilityMeasure ν := recoveryAverageLaw_probability hh
  let G := fun i t => ∫⁻ r,L.gradientRow η i t r ∂ν
  let D := fun i t => ∫⁻ r,L.displacementRow d i t r ∂ν
  let M := fun i t => L.patch i t univ
  let R := fun i t => ∫⁻ r,L.errorRow c C i t r ∂ν
  let a := ENNReal.ofReal (2*K*d/(h*η^2))
  let b := ENNReal.ofReal (K*d/η^2)
  have hm (i : ι) : Measurable (M i) := recoveryPatchLaw_mass_measurable (weighted L.ρ) (L.a_measurable i)
  have hD (i : ι) : Measurable (D i) := (L.displacementRow_measurable d i).lintegral_prod_right'
  have hR (i : ι) : Measurable (R i) := (L.errorRow_measurable c C i).lintegral_prod_right'
  have hl : recoveryBracket L.indices L.weight L.T G ≤
      recoveryBracket L.indices L.weight L.T (fun i t => (D i t+a*M i t)+b*R i t) := by
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [logTime_ae_pos L.T,hAmp i hi] with t ht htAmp
    let _ : IsFiniteMeasure (L.patch i t) := L.patch_finite i t
    exact hFinite hn (L.patch i t) (L.patch_support i t) (L.f_smooth i) L.density_continuous
      (L.b_continuous i) htAmp L.scale_pos ht hh hη (L.charge i) hd
  rw [recoveryBracket_add _ _ _ (F := fun i t => D i t+a*M i t) (G := fun i t => b*R i t)
      (fun i _ => (hD i).add ((hm i).const_mul a)),
    recoveryBracket_add _ _ _ (F := D) (G := fun i t => a*M i t) (fun i _ => hD i),
    recoveryBracket_const_mul _ _ _ (F := M) (fun i _ => hm i),
    recoveryBracket_const_mul _ _ _ (F := R) (fun i _ => hR i)] at hl
  change _ ≤ _ + a*L.mass+b*L.errorAverage c C h
  unfold gradient displacement
  rw [← hg,← hδ]
  exact hl

end RecoveryGradientList

end YauGap.Recovery
