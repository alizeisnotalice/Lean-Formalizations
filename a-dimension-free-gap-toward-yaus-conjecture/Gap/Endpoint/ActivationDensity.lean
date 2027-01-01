module

public import Gap.Endpoint.Activation
public import Gap.Selection.FirstVariationDensity
public import Gap.Selection.WeightedHeatSemigroup

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry Selection Heat
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- The actual heat density of a restricted finite round measure is
dominated by the actual heat density of the full measure. -/
theorem firstVariationDensity_mono_measure (hn : 0 < n) {σ ν : Measure (Amb n)}
    [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    (hν : ν ≤ σ) {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    firstVariationDensity ν t x ≤ firstVariationDensity σ t x := by
  unfold firstVariationDensity
  exact integral_mono_measure hν
    (hσ.mono fun y hy => (kernel_positive hn ht hx hy).le)
    ((finite_round_param hσ).integrable (kernel_slice hn ht x).continuous)

/-- The constant mode in the actual round heat pairing bounds the
measure of the low final density set in the (P:15) activation argument. -/
theorem low_final_round_heat_mass (hn : 0 < n) (σ : Measure (Amb n))
    [IsFiniteMeasure σ] (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) :
    σ.real {x | firstVariationDensity σ t x ≤ C} ≤ C := by
  let S := {x | firstVariationDensity σ t x ≤ C}
  have hS : MeasurableSet S :=
    measurableSet_le (firstVariationDensity_smooth hn hσ ht).continuous.measurable measurable_const
  let ν := σ.restrict S
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n := ae_restrict_of_ae hσ
  have hν₁ : ν ≤ σ := Measure.restrict_le_self
  let u := firstVariationDensity ν (t/2)
  let v := firstVariationDensity ν t
  have hu : Continuous u := (firstVariationDensity_smooth hn hν (half_pos ht)).continuous
  have hv : Continuous v := (firstVariationDensity_smooth hn hν ht).continuous
  have hPair : (∫ x, u x^2 ∂round n) = ∫ x, v x ∂ν := by
    have hPair' := firstVariationDensity_duality hn hν (half_pos ht) hu
    change (∫ x, u x*u x ∂round n) = ∫ x, heatApply (Heat.kernel n) (t/2) u x ∂ν at hPair'
    simp_rw [pow_two]
    rw [hPair']
    apply integral_congr_ae
    filter_upwards [hν] with x hx
    have h := weightedHeatDensity_semigroup hn hν (half_pos ht) (half_pos ht)
      (w := fun _ => (1 : ℝ)) continuous_const hx
    have hd (r : ℝ) : weightedHeatDensity (Heat.kernel n) ν (fun _ => 1) r =
        firstVariationDensity ν r := by
      funext y
      simp only [weightedHeatDensity,firstVariationDensity,mul_one]
    rw [hd,hd,add_halves] at h
    exact h
  have hSmall : ∀ᵐ x ∂ν, v x ≤ C := by
    filter_upwards [ae_restrict_mem hS,hν] with x hx hx'
    exact (firstVariationDensity_mono_measure hn hσ hν₁ ht hx').trans hx
  have hV := retained_mass_le_of_low_heat_density (round n) ν u v hC
    ((isotropic_round_stress hn).integrable hu)
    ((isotropic_round_stress hn).integrable (hu.pow 2))
    ((finite_round_param hν).integrable hv)
    (firstVariationDensity_mass hn hν (half_pos ht)) hPair hSmall
  rwa [Measure.real, Measure.restrict_apply_univ] at hV

/-- Transfer the bound to the common probability mass on the retained
positive levels of the actual cutoff density. -/
theorem low_final_round_heat_discard (hn : 0 < n) (τ : Measure (Amb n))
    [IsFiniteMeasure τ] (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n)
    {W : Amb n → ℝ} {B : ℝ} (hWB : ∀ᵐ x ∂τ, W x ≤ B)
    {Y : Set (Amb n)} (hY : MeasurableSet Y) {w₀ t C : ℝ}
    (hw₀ : 0 < w₀) (ht : 0 < t) (hC : 0 ≤ C)
    (hPos : ∀ᵐ x ∂τ.restrict Y, w₀ ≤ W x) :
    let σ := τ.withDensity (fun x => ENNReal.ofReal (W x))
    τ.real (Y ∩ {x | firstVariationDensity σ t x ≤ C}) ≤ C/w₀ := by
  let σ := τ.withDensity (fun x => ENNReal.ofReal (W x))
  have hDom : σ univ ≤ ENNReal.ofReal B * τ univ := by
    rw [show σ univ = _ from withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_const]
    exact lintegral_mono_ae (hWB.mono fun _ h => ENNReal.ofReal_le_ofReal h)
  let _ : IsFiniteMeasure σ :=
    ⟨hDom.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top τ _))⟩
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := (withDensity_absolutelyContinuous τ _) hτ
  let S := {x | firstVariationDensity σ t x ≤ C}
  have hS : MeasurableSet S :=
    measurableSet_le (firstVariationDensity_smooth hn hσ ht).continuous.measurable measurable_const
  have hD : ENNReal.ofReal w₀ * τ (Y∩S) ≤ σ (Y∩S) := by
    rw [show σ (Y∩S) = _ from withDensity_apply _ (hY.inter hS),
      ← Measure.restrict_apply_univ (s := Y∩S) (μ := τ), ← lintegral_const]
    apply lintegral_mono_ae
    have hPos' : ∀ᵐ x ∂τ.restrict (Y∩S), w₀ ≤ W x :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono
        (inter_subset_left : Y∩S ⊆ Y) le_rfl)) hPos
    exact hPos'.mono fun _ hy => ENNReal.ofReal_le_ofReal hy
  have hSbound := low_final_round_heat_mass hn σ hσ ht hC
  change σ.real S ≤ C at hSbound
  have hSub : σ (Y∩S) ≤ σ S := measure_mono inter_subset_right
  have hDreal := ENNReal.toReal_mono (measure_ne_top σ S) (hD.trans hSub)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₀.le] at hDreal
  change w₀ * τ.real (Y∩S) ≤ σ.real S at hDreal
  change τ.real (Y∩S) ≤ C/w₀
  exact (le_div_iff₀ hw₀).2 (by simpa only [mul_comm] using hDreal.trans hSbound)

end YauGap.Endpoint
