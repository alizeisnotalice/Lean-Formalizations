module

public import Gap.Geometry.RoundBochnerScale
public import Gap.Geometry.ChargeExtension

/-! # Scaling covariant derivatives of tangent vector fields -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- A radial correction with zero value on the sphere has zero tangential
covariant derivative there. -/
theorem covD_proj_field_eq (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (ht : ⟪Y x, x⟫_ℝ = 0) :
    covD (fun z => proj z (Y z)) x = covD Y x := by
  let R := fun z : Amb n => ⟪z, Y z⟫_ℝ
  have hR : DifferentiableAt ℝ R x := differentiableAt_id.inner ℝ
    (hY.differentiable (by simp) x)
  have he : R x = 0 := (real_inner_comm (Y x) x).trans ht
  have hd := (hY.differentiable (by simp) x).hasFDerivAt.sub
    ((hR.hasFDerivAt.smul (hasFDerivAt_id x)).const_smul (n : ℝ)⁻¹)
  change HasFDerivAt (fun z => proj z (Y z)) _ x at hd
  unfold covD
  rw [hd.fderiv]
  ext1 z
  let w := proj x z
  change proj x (fderiv ℝ Y x w - (n : ℝ)⁻¹ •
    (R x • w + fderiv ℝ R x w • x)) = proj x (fderiv ℝ Y x w)
  rw [map_sub, map_smul, map_add, he, zero_smul, map_zero, zero_add,
    map_smul, proj_position_zero hn hx, smul_zero, smul_zero, sub_zero]

theorem radial_field_eq_dilate_projected (hn : 0 < n) (Y : Amb n → Amb n) :
    Hodge.radialTangentField (fun y : Amb n => Y (Real.sqrt (n : ℝ) • y)) =
      fun y => proj (Real.sqrt (n : ℝ) • radialRetraction y)
        (Y (Real.sqrt (n : ℝ) • radialRetraction y)) := by
  funext y
  rw [Hodge.radialTangentField, proj_scale_eq_unit hn, Hodge.sphereTangentProjection_apply,
    roundProjection, real_inner_comm]

theorem covariantDerivative_tangent_dilate (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) {x : Amb n} (hx : ‖x‖ = 1)
    (ht : ⟪Y (Real.sqrt (n : ℝ) • x), Real.sqrt (n : ℝ) • x⟫_ℝ = 0) :
    Hodge.covariantDerivative (fun y : Amb n => Y (Real.sqrt (n : ℝ) • y)) x =
      Real.sqrt (n : ℝ) • covD Y (Real.sqrt (n : ℝ) • x) := by
  let r := Real.sqrt (n : ℝ)
  let P := Hodge.sphereTangentProjection x
  let Z := fun z : Amb n => proj z (Y z)
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hs : ‖r • x‖ = Real.sqrt (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx, mul_one]
  have hR := (contDiffAt_radialRetraction (k := 1) hx0).differentiableAt_one
  have hZ : ContDiff ℝ ∞ Z := contDiff_proj.clm_apply hY
  have hG : DifferentiableAt ℝ (fun y => Z (r • y)) (radialRetraction x) :=
    (hZ.comp (contDiff_id.const_smul r)).differentiable (by simp) _
  have he : fderiv ℝ (Hodge.radialTangentField (fun y : Amb n => Y (r • y))) x =
      (r • fderiv ℝ Z (r • x)).comp (fderiv ℝ radialRetraction x) := by
    rw [radial_field_eq_dilate_projected hn]
    change fderiv ℝ ((fun y => Z (r • y)) ∘ radialRetraction) x = _
    rw [fderiv_comp x hG hR, fderiv_comp_smul, radialRetraction_eq_self_of_norm_eq_one hx]
  have hRP : fderiv ℝ radialRetraction x = P := by
    ext1 z
    rw [fderiv_radialRetraction_eq_roundProjection hx, roundProjection,
      Hodge.sphereTangentProjection_apply, real_inner_comm]
  rw [← covD_proj_field_eq hn hY hs ht]
  change Hodge.covariantDerivative (fun y : Amb n => Y (r • y)) x = r • covD Z (r • x)
  unfold Hodge.covariantDerivative covD
  rw [he, hRP, proj_scale_eq_unit hn]
  ext1 z
  change P (r • fderiv ℝ Z (r • x) (P z)) = r • P (fderiv ℝ Z (r • x) (P z))
  exact map_smul P r _

end YauGap.Geometry
