module

public import Gap.Geometry.RoundUnitScale
public import Gap.Geometry.Dilation
public import Gap.Core.RoundVolume

/-! # Stokes for normalized Hausdorff round area -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Geometry

variable {n : ℕ}

/-- The radius-(sqrt n) volume obtained by pushing forward probability
Hausdorff area on the unit sphere. -/
def roundAreaFromUnit (n : ℕ) : Measure (Amb n) :=
  Measure.map (fun x => Real.sqrt (n : ℝ) • x)
    (normalizedArea (n + 1) (sphere 0 1))

theorem integral_roundAreaFromUnit_divS_eq_zero (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, divS Y x ∂roundAreaFromUnit n) = 0 := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let e := (Homeomorph.smulOfNeZero r hr.ne' : Amb n ≃ₜ Amb n).toMeasurableEquiv
  have hY' : ContDiff ℝ ∞ (fun x => Y (r • x)) := hY.comp (contDiff_id.const_smul r)
  have hTan' : ∀ x, ‖x‖ = 1 → ⟪x, Y (r • x)⟫_ℝ = 0 := by
    intro x hx
    have hx' : ‖r • x‖ = Real.sqrt (n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx, mul_one]
    have h := hTan _ hx'
    rw [real_inner_smul_right, real_inner_comm x] at h
    exact (mul_eq_zero.mp h).resolve_left hr.ne'
  let S := sphere (0 : Amb n) 1
  have hEq : (fun x => r * divS Y (r • x)) =ᵐ[(μHE[n + 1] : Measure (Amb n)).restrict S]
      fun x => sphereDivergence (fun y => Y (r • y)) x := by
    have hS : MeasurableSet S := isClosed_sphere.measurableSet
    filter_upwards [ae_restrict_mem hS] with x hx
    exact (sphereDivergence_dilate hn (mem_sphere_zero_iff_norm.mp hx)).symm
  have hZero : (∫ x in S, divS Y (r • x) ∂(μHE[n + 1] : Measure (Amb n))) = 0 := by
    have hi := integral_congr_ae hEq
    rw [integral_const_mul, integral_sphereDivergence_eq_zero hY' hTan'] at hi
    exact (mul_eq_zero.mp hi).resolve_left hr.ne'
  change (∫ x, divS Y x ∂Measure.map e (normalizedArea (n + 1) S)) = 0
  rw [e.measurableEmbedding.integral_map]
  change (∫ x, divS Y (r • x) ∂normalizedArea (n + 1) S) = 0
  rw [normalizedArea, integral_smul_measure]
  change _ • (∫ x in S, divS Y (r • x) ∂(μHE[n + 1] : Measure (Amb n))) = 0
  rw [hZero, smul_zero]

/-- The isotropic tangent stress of trace (n). -/
def isotropicStress (x : Amb n) : End n := ((n : ℝ) / ((n : ℝ) + 1)) • proj x

theorem isotropicStress_admissible (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    Admissible x (isotropicStress x) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnp : 0 ≤ (n : ℝ) := by positivity
  let a := (n : ℝ) / ((n : ℝ) + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    rw [show a = (n : ℝ) / ((n : ℝ) + 1) from rfl, div_le_one (by positivity)]
    linarith
  have hRad : proj x x = 0 := by
    rw [proj_apply, real_inner_self_eq_norm_sq, hx, Real.sq_sqrt hnp, smul_smul,
      inv_mul_cancel₀ hn0, one_smul, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change a • proj x x = 0
    rw [hRad, smul_zero]
  · intro u v
    change ⟪a • proj x u, v⟫_ℝ = ⟪u, a • proj x v⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, proj_inner_swap]
  · intro u
    change 0 ≤ ⟪a • proj x u, u⟫_ℝ
    rw [real_inner_smul_left, inner_proj_norm hn hx]
    positivity
  · intro u
    change ⟪a • proj x u, u⟫_ℝ ≤ ‖u‖ ^ 2
    have hq := sq_nonneg ‖u - proj x u‖
    rw [norm_sub_sq_real, real_inner_comm (proj x u) u, inner_proj_norm hn hx] at hq
    rw [real_inner_smul_left, inner_proj_norm hn hx]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha1).trans (by linarith)
  · change LinearMap.trace ℝ (Amb n) (a • proj x).toLinearMap = _
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, trace_proj hn hx]
    change a * ((n : ℝ) + 1) = _
    exact div_mul_cancel₀ _ (by positivity)


theorem round_eq_roundAreaFromUnit (n : ℕ) : round n = roundAreaFromUnit n := by
  rw [round_eq_map_sphereVolume]
  have hs : Metric.sphere (0 : Amb n) 1 = {x | ‖x‖ = 1} := by
    ext x
    exact mem_sphere_zero_iff_norm
  simp only [roundAreaFromUnit, normalizedArea, embeddedArea, Harmonic.sphereVolume,
    Absorption.sphereMeasure, hs]

/-- Stokes for the sphere of radius `√n`, with genuine probability volume. -/
theorem integral_divS_eq_zero (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, divS Y x ∂round n) = 0 := by
  rw [round_eq_roundAreaFromUnit]
  exact integral_roundAreaFromUnit_divS_eq_zero hn hY hTan

theorem isotropic_stressDivTest (hn : 0 < n) {Y : Amb n → Amb n} {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    stressDivTest isotropicStress Y x = ((n : ℝ) / ((n : ℝ) + 1)) * divS Y x := by
  have h := trace_covD_stress (A := isotropicStress) (Y := Y) (isotropicStress_admissible hn hx)
  rw [← h]
  let a := (n : ℝ) / ((n : ℝ) + 1)
  have hP : (proj x).comp (proj x) = proj x := ContinuousLinearMap.ext (proj_idempotent hn hx)
  change LinearMap.trace ℝ (Amb n) ((a • proj x).comp ((proj x).comp
    ((fderiv ℝ Y x).comp (proj x)))).toLinearMap = _
  rw [ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.comp_assoc, hP,
    ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl

/-- The actual round probability volume paired with its isotropic stress. -/
theorem isotropic_round_stress (hn : 0 < n) : IsStress (round n) isotropicStress := by
  refine ⟨round_probability n, round_support n, ?_, ?_, ?_⟩
  · exact (continuous_proj.const_smul ((n : ℝ) / ((n : ℝ) + 1))).aestronglyMeasurable
  · exact (round_support n).mono fun x hx => isotropicStress_admissible hn hx
  · intro Y hY hTan
    have heq := integral_congr_ae ((round_support n).mono fun x hx =>
      isotropic_stressDivTest (Y := Y) hn hx)
    rw [heq, integral_const_mul, integral_divS_eq_zero hn hY hTan, mul_zero]

end YauGap.Geometry
