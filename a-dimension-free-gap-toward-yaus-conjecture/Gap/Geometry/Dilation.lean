module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Ring

/-! # Area normalization and dilation -/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace MeasureTheory Pointwise
open MeasureTheory Set

namespace YauGap.Geometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The unnormalized embedded Euclidean area measure. -/
def embeddedArea (d : ℕ) (M : Set V) : Measure V :=
  (μHE[d] : Measure V).restrict M

/-- Area measure divided by total area. -/
def normalizedArea (d : ℕ) (M : Set V) : Measure V :=
  (embeddedArea d M univ)⁻¹ • embeddedArea d M

theorem isProbabilityMeasure_normalizedArea {d : ℕ} {M : Set V}
    (hpos : embeddedArea d M univ ≠ 0) (hfin : embeddedArea d M univ ≠ ∞) :
    IsProbabilityMeasure (normalizedArea d M) := by
  rw [isProbabilityMeasure_iff, normalizedArea, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos hfin

theorem dilate_preimage_inter (r : ℝ) (hr : r ≠ 0) (M T : Set V) :
    (fun x : V => r • x) ⁻¹' T ∩ M = r⁻¹ • (T ∩ (r • M)) := by
  ext x
  constructor
  · rintro ⟨ht, hm⟩
    exact ⟨r • x, ⟨ht, ⟨x, hm, rfl⟩⟩, inv_smul_smul₀ hr x⟩
  · rintro ⟨y, ⟨ht, z, hm, rfl⟩, rfl⟩
    exact ⟨by simpa only [Set.mem_preimage, inv_smul_smul₀ hr], by simpa only [inv_smul_smul₀ hr]⟩
  
/-- The area measure pushed forward by a nonzero homothety equals the area of the
image multiplied by the inverse (d)-dimensional Jacobian. -/
theorem map_embeddedArea_dilation (d : ℕ) {M : Set V} (hM : MeasurableSet M)
    {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x : V => r • x) (embeddedArea d M) =
      (‖r⁻¹‖₊ : ℝ≥0∞) ^ d • embeddedArea d (r • M) := by
  have hrm : Measurable (fun x : V => r • x) := (continuous_const.smul continuous_id).measurable
  have hMr : MeasurableSet (r • M) := by
    have he : r • M = (fun x : V => r⁻¹ • x) ⁻¹' M := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [Set.mem_preimage, inv_smul_smul₀ hr]
      · intro hx
        exact ⟨r⁻¹ • x, hx, smul_inv_smul₀ hr x⟩
    rw [he]
    exact hM.preimage (continuous_const.smul continuous_id).measurable
  ext T hT
  rw [Measure.map_apply hrm hT, embeddedArea,
    Measure.restrict_apply (hrm hT), dilate_preimage_inter r hr M T,
    Measure.euclideanHausdorffMeasure_smul₀ d (inv_ne_zero hr),
    smul_apply, embeddedArea, Measure.restrict_apply hT]
  simp only [nnNorm_inv, ← ENNReal.coe_pow, inv_pow]
  rfl

/-- Normalized area is transported exactly by dilation. -/
theorem map_normalizedArea_dilation (d : ℕ) {M : Set V} (hM : MeasurableSet M)
    {r : ℝ} (hr : r ≠ 0) :
    Measure.map (fun x : V => r • x) (normalizedArea d M) =
      normalizedArea d (r • M) := by
  have hrm : Measurable (fun x : V => r • x) := (continuous_const.smul continuous_id).measurable
  have harea := map_embeddedArea_dilation d hM hr
  have hμ : embeddedArea d M univ =
      (‖r⁻¹‖₊ : ℝ≥0∞) ^ d * embeddedArea d (r • M) univ := by
    calc
      _ = Measure.map (fun x : V => r • x) (embeddedArea d M) univ := by
        rw [Measure.map_apply hrm MeasurableSet.univ, preimage_univ]
      _ = _ := by rw [harea, smul_apply, smul_eq_mul]
  have hJ0 : (‖r⁻¹‖₊ : ℝ≥0∞) ^ d ≠ 0 := by
    have hnorm : ‖r⁻¹‖₊ ≠ 0 := by simpa using inv_ne_zero hr
    exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hnorm)
  have hJtop : (‖r⁻¹‖₊ : ℝ≥0∞) ^ d ≠ ∞ := by simp
  rw [normalizedArea, Measure.map_smul _ hrm.aemeasurable, harea, normalizedArea, smul_smul, hμ,
    ENNReal.mul_inv (Or.inl hJ0) (Or.inl hJtop), mul_comm ((‖r⁻¹‖₊ : ℝ≥0∞) ^ d)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel hJ0 hJtop, mul_one]

variable [CompleteSpace V]

/-- The differential of the dilated test acquires exactly the inverse scale. -/
theorem gradient_dilated_test (r : ℝ) (hr : r ≠ 0) (f : V → ℝ) (x : V) :
    gradient (fun y => f (r⁻¹ • y)) (r • x) = r⁻¹ • gradient f x := by
  simp only [gradient, fderiv_comp_smul, inv_smul_smul₀ hr, map_smul]

/-- Pointwise energy scaling for any linear stress transported by dilation. -/
theorem energy_dilated_test (r : ℝ) (hr : r ≠ 0) (f : V → ℝ) (x : V)
    (A : V →L[ℝ] V) :
    ⟪gradient (fun y => f (r⁻¹ • y)) (r • x),
      A (gradient (fun y => f (r⁻¹ • y)) (r • x))⟫_ℝ =
      (r ^ 2)⁻¹ * ⟪gradient f x, A (gradient f x)⟫_ℝ := by
  rw [gradient_dilated_test r hr, map_smul, real_inner_smul_left, real_inner_smul_right, ← inv_pow]
  ring

end YauGap.Geometry
