module

public import Gap.Geometry.TensorPairing
public import YauGap.Geometry.ReillyClosedSphereStokes
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Scaling between the unit sphere and the Ricci-one sphere -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem divS_eq_trace_sub {Y : Amb n → Amb n} (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    divS Y x = LinearMap.trace ℝ (Amb n) (fderiv ℝ Y x).toLinearMap -
      (n : ℝ)⁻¹ * ⟪fderiv ℝ Y x x, x⟫_ℝ := by
  let P := proj x
  let T := fderiv ℝ Y x
  have hP : P.comp P = P := ContinuousLinearMap.ext (proj_idempotent hn hx)
  change LinearMap.trace ℝ (Amb n) (P.comp (T.comp P)).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.trace_comp_comm' (T.toLinearMap.comp P.toLinearMap),
    LinearMap.comp_assoc, ← ContinuousLinearMap.toLinearMap_comp, hP,
    ← ContinuousLinearMap.toLinearMap_comp]
  change LinearMap.trace ℝ (Amb n) (T.comp (proj x)).toLinearMap = _
  have he : (T.comp (proj x)).toLinearMap =
      T.toLinearMap - (n : ℝ)⁻¹ • (innerSL ℝ x).toLinearMap.smulRight (T x) := by
    ext y
    simp [T, proj_apply]
  rw [he, map_sub, map_smul, smul_eq_mul, LinearMap.trace_smulRight]
  change LinearMap.trace ℝ (Amb n) T.toLinearMap - (n : ℝ)⁻¹ * ⟪x, T x⟫_ℝ =
    LinearMap.trace ℝ (Amb n) T.toLinearMap - (n : ℝ)⁻¹ * ⟪T x, x⟫_ℝ
  rw [real_inner_comm x (T x)]

/-- A dilated field has unit-sphere divergence equal to the dilation factor
times its divergence on the sphere of radius (sqrt n). -/
theorem sphereDivergence_dilate (hn : 0 < n) {Y : Amb n → Amb n} {x : Amb n}
    (hx : ‖x‖ = 1) :
    sphereDivergence (fun y => Y (Real.sqrt (n : ℝ) • y)) x =
      Real.sqrt (n : ℝ) * divS Y (Real.sqrt (n : ℝ) • x) := by
  let r := Real.sqrt (n : ℝ)
  have hnn : 0 ≤ (n : ℝ) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : ‖r • x‖ = Real.sqrt (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hx, mul_one]
  rw [sphereDivergence, fderiv_comp_smul, divS_eq_trace_sub hn hs]
  let T := fderiv ℝ Y (r • x)
  change LinearMap.trace ℝ (Amb n) (r • T.toLinearMap) - ⟪r • T x, x⟫_ℝ =
    r * (LinearMap.trace ℝ (Amb n) T.toLinearMap - (n : ℝ)⁻¹ * ⟪T (r • x), r • x⟫_ℝ)
  rw [map_smul, smul_eq_mul, map_smul, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right]
  have hsq : r * r = (n : ℝ) := by rw [← pow_two, Real.sq_sqrt hnn]
  rw [show (n : ℝ)⁻¹ * (r * (r * ⟪T x, x⟫_ℝ)) = ⟪T x, x⟫_ℝ by
    rw [← mul_assoc r, hsq, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]]
  ring

end YauGap.Geometry
