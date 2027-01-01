module

public import Gap.Recovery.GradientSequence
public import Gap.Selection.ActualDyadicPartition
public import Gap.Selection.HeatBandGaussian
public import Gap.Moving.RoundTransition

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

/-- Gaussian-weight summation for the actual logarithmic dyadic
partition. The measure can be a weighted finite list of log-time
occupation laws. The per-band input is the integrated error budget. -/
theorem recovery_band_error_sum {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {g : X → ℝ} (hg : Measurable g) {error ratio : X → ℝ≥0∞}
    (he : Measurable error) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) {B : ℝ≥0∞}
    (hMass : ∀ j : ℤ, ∫⁻ x in logarithmicDyadicBands g j,error x ∂ν ≤ B)
    (hRatio : ∀ j : ℤ, ∀ᵐ x ∂ν.restrict (logarithmicDyadicBands g j),
      ratio x ≤ ENNReal.ofReal (D*Real.exp (-c*(j:ℝ)^2))) :
    (∫⁻ x,ratio x*error x ∂ν) ≤
      ENNReal.ofReal (D*(∑' j : ℤ, Real.exp (-c*(j:ℝ)^2)))*B := by
  let w := fun j : ℤ => D*Real.exp (-c*(j:ℝ)^2)
  have hw : Summable w := (summable_integer_gaussian hc).mul_left D
  have hw₀ (j : ℤ) : 0 ≤ w j := mul_nonneg hD (Real.exp_nonneg _)
  let S := logarithmicDyadicBands g
  have hS (j : ℤ) : MeasurableSet (S j) := logarithmicDyadicBands_measurable hg j
  have hDisj := logarithmicDyadicBands_disjoint g
  have hCover := logarithmicDyadicBands_cover g
  have hJ (j : ℤ) : (∫⁻ x in S j,ratio x*error x ∂ν) ≤ ENNReal.ofReal (w j)*B := by
    have h : (∫⁻ x in S j,ratio x*error x ∂ν) ≤
        ∫⁻ x in S j,ENNReal.ofReal (w j)*error x ∂ν :=
      lintegral_mono_ae ((hRatio j).mono fun x hx => mul_le_mul_of_nonneg_right hx (show 0 ≤ error x from bot_le))
    exact h.trans (by rw [lintegral_const_mul _ he]; exact mul_le_mul_of_nonneg_left (hMass j) bot_le)
  calc
    _ = ∑' j : ℤ, ∫⁻ x in S j,ratio x*error x ∂ν := by
      rw [← lintegral_iUnion hS hDisj, hCover, Measure.restrict_univ]
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (w j)*B := tsum_le_tsum hJ
    _ = _ := by rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg hw₀ hw,tsum_mul_left]
 
/-- The (M:24) dyadic error budget bounds the actual spherical heat
error in (M:30). The pointwise input is the forward density bound
(M:6) for the patch law at the chosen heat fraction. -/
theorem recovery_error_from_round_heat_bands {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {n : ℕ} {g : X → ℝ} (hg : Measurable g)
    {position : X → Amb n} {law : X → Measure (Amb n)}
    {t s : X → ℝ} (ht : ∀ᵐ a ∂ν, 0 < t a) (hs : ∀ᵐ a ∂ν, 0 < s a)
    {r h c D : ℝ} (hh : 0 < h) (hr : r ∈ Ioc h (2*h)) (hc : 0 < c) (hD : 0 ≤ D)
    {A : X → ℝ≥0∞} (hA : Measurable A) {B : ℝ≥0∞}
    (hMass : ∀ j : ℤ, ∫⁻ a in logarithmicDyadicBands g j,A a ∂ν ≤ B)
    (hDensity : ∀ j : ℤ, ∀ᵐ a ∂ν.restrict (logarithmicDyadicBands g j),
      (∫ y, kernel n (r*t a) y (position a) ∂law a) ≤
        D*(s a/t a)*(t a/(r*t a))^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2)) :
    (∫⁻ a, ENNReal.ofReal ((t a/s a)*(∫ y,kernel n (r*t a) y (position a) ∂law a))*A a ∂ν) ≤
      ENNReal.ofReal (D*(h⁻¹)^(51/100 : ℝ)*(∑' j : ℤ,Real.exp (-c*(j:ℝ)^2)))*B := by
  let K := D*(h⁻¹)^(51/100 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr₀ : 0 < r := hh.trans hr.1
  apply recovery_band_error_sum ν hg hA hc hK hMass
  intro j
  filter_upwards [hDensity j,ae_restrict_of_ae ht,ae_restrict_of_ae hs] with a ha ht' hs'
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left ha (div_nonneg ht'.le hs'.le)).trans ?_
  have he : (t a/s a)*(D*(s a/t a)*(t a/(r*t a))^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2)) =
      D*(r⁻¹)^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2) := by
    rw [show t a/(r*t a) = r⁻¹ by field_simp]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (inv_nonneg.mpr hr₀.le) ((inv_le_inv₀ hr₀ hh).2 hr.1.le)
      (by norm_num : (0:ℝ) ≤ 51/100)) hD) (Real.exp_nonneg _)

/-- The same true heat budget also permits integration over the
fraction parameter in the physical occupation law. -/
theorem recovery_error_from_variable_fraction_heat_bands {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {n : ℕ} {g : X → ℝ} (hg : Measurable g)
    {position : X → Amb n} {law : X → Measure (Amb n)}
    {t s : X → ℝ} (ht : ∀ᵐ a ∂ν, 0 < t a) (hs : ∀ᵐ a ∂ν, 0 < s a)
    {r : X → ℝ} {h c D : ℝ} (hh : 0 < h) (hr : ∀ᵐ a ∂ν, r a ∈ Ioc h (2*h)) (hc : 0 < c) (hD : 0 ≤ D)
    {A : X → ℝ≥0∞} (hA : Measurable A) {B : ℝ≥0∞}
    (hMass : ∀ j : ℤ, ∫⁻ a in logarithmicDyadicBands g j,A a ∂ν ≤ B)
    (hDensity : ∀ j : ℤ, ∀ᵐ a ∂ν.restrict (logarithmicDyadicBands g j),
      (∫ y, kernel n (r a*t a) y (position a) ∂law a) ≤
        D*(s a/t a)*(t a/(r a*t a))^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2)) :
    (∫⁻ a, ENNReal.ofReal ((t a/s a)*(∫ y,kernel n (r a*t a) y (position a) ∂law a))*A a ∂ν) ≤
      ENNReal.ofReal (D*(h⁻¹)^(51/100 : ℝ)*(∑' j : ℤ,Real.exp (-c*(j:ℝ)^2)))*B := by
  let K := D*(h⁻¹)^(51/100 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply recovery_band_error_sum ν hg hA hc hK hMass
  intro j
  filter_upwards [hDensity j,ae_restrict_of_ae ht,ae_restrict_of_ae hs,ae_restrict_of_ae hr] with a ha ht' hs' hra
  have hr₀ : 0 < r a := hh.trans hra.1
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left ha (div_nonneg ht'.le hs'.le)).trans ?_
  have he : (t a/s a)*(D*(s a/t a)*(t a/(r a*t a))^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2)) =
      D*((r a)⁻¹)^(51/100 : ℝ)*Real.exp (-c*(j:ℝ)^2) := by
    rw [show t a/(r a*t a) = (r a)⁻¹ by field_simp]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (inv_nonneg.mpr hr₀.le) ((inv_le_inv₀ hr₀ hh).2 hra.1.le)
      (by norm_num : (0:ℝ) ≤ 51/100)) hD) (Real.exp_nonneg _)

end YauGap.Recovery
