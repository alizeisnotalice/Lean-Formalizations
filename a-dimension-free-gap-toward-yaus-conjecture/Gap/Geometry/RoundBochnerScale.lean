module

public import Gap.Geometry.RoundHessian
public import YauGap.Hodge.BochnerIntegral

/-! # Scaling the geometry of the integrated Bochner formula -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Geometry

variable {n : ℕ}

theorem proj_scale_eq_unit (hn : 0 < n) (x : Amb n) :
    proj (Real.sqrt (n : ℝ) • x) = Hodge.sphereTangentProjection x := by
  ext1 z
  let r := Real.sqrt (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r * r = (n : ℝ) := by rw [← pow_two, Real.sq_sqrt (by positivity)]
  rw [proj_apply, Hodge.sphereTangentProjection_apply, real_inner_smul_left, smul_smul, smul_smul]
  congr 1
  have he : (n : ℝ)⁻¹ * (r * ⟪x, z⟫_ℝ) * r = ⟪x, z⟫_ℝ := by
    calc
      _ = (n : ℝ)⁻¹ * (r * r) * ⟪x, z⟫_ℝ := by ring
      _ = _ := by rw [hr, inv_mul_cancel₀ hn0, one_mul]
  rw [he]

/-- The unit-sphere radial extension of a rescaled ambient gradient is the
radial extension of the Ricci-one sphere gradient. -/
theorem radial_gradient_scaled (hn : 0 < n) (f : Amb n → ℝ) :
    Hodge.radialTangentField (fun y : Amb n => gradient f (Real.sqrt (n : ℝ) • y)) =
      fun y => gradS f (Real.sqrt (n : ℝ) • radialRetraction y) := by
  funext y
  rw [Hodge.radialTangentField, gradS, proj_scale_eq_unit hn, Hodge.sphereTangentProjection_apply,
    roundProjection, real_inner_comm]

theorem covariantDerivative_dilate (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = 1) :
    Hodge.covariantDerivative (fun y : Amb n => gradient f (Real.sqrt (n : ℝ) • y)) x =
      Real.sqrt (n : ℝ) • hessS f (Real.sqrt (n : ℝ) • x) := by
  let r := Real.sqrt (n : ℝ)
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hR := (contDiffAt_radialRetraction (k := 1) hx0).differentiableAt_one
  have hG : DifferentiableAt ℝ (fun y => gradS f (r • y)) (radialRetraction x) :=
    ((contDiff_gradS hf).comp (contDiff_id.const_smul r)).differentiable (by simp) _
  have he : fderiv ℝ (Hodge.radialTangentField (fun y : Amb n => gradient f (r • y))) x =
      (r • fderiv ℝ (gradS f) (r • x)).comp (fderiv ℝ radialRetraction x) := by
    rw [radial_gradient_scaled hn]
    change fderiv ℝ ((fun y => gradS f (r • y)) ∘ radialRetraction) x = _
    rw [fderiv_comp x hG hR, fderiv_comp_smul, radialRetraction_eq_self_of_norm_eq_one hx]
  unfold Hodge.covariantDerivative hessS covD
  rw [he, proj_scale_eq_unit hn]
  let P := Hodge.sphereTangentProjection x
  have hRP : fderiv ℝ radialRetraction x = P := by
    ext1 z
    rw [fderiv_radialRetraction_eq_roundProjection hx, roundProjection,
      Hodge.sphereTangentProjection_apply, real_inner_comm]
  rw [hRP]
  ext1 z
  change P (r • fderiv ℝ (gradS f) (r • x) (P z)) = r • P (fderiv ℝ (gradS f) (r • x) (P z))
  exact map_smul P r _

theorem tensorNormSquared_eq_hsSq (T : End n) :
    Hodge.tensorNormSquared T = hsSq T := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [hsSq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ j, ⟪b i, T (b j)⟫_ℝ ^ 2) = ∑ i, ∑ j, ⟪b j, T (b i)⟫_ℝ ^ 2
  exact Finset.sum_comm

theorem hsSq_smul (a : ℝ) (T : End n) : hsSq (a • T) = a ^ 2 * hsSq T := by
  rw [hsSq, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

theorem sphereDivergence_radial_eq_trace_covD (V : Amb n → Amb n) (x : Amb n) :
    sphereDivergence (Hodge.radialTangentField V) x =
      LinearMap.trace ℝ (Amb n) (Hodge.covariantDerivative V x).toLinearMap := by
  have hrad := Hodge.fderiv_radialTangentField_self V x
  rw [sphereDivergence, hrad, inner_zero_left, sub_zero, Hodge.covariantDerivative,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro y
  change fderiv ℝ (Hodge.radialTangentField V) x y =
    fderiv ℝ (Hodge.radialTangentField V) x (Hodge.sphereTangentProjection x y)
  rw [Hodge.sphereTangentProjection_apply, map_sub, map_smul, hrad, smul_zero, sub_zero]

end YauGap.Geometry
