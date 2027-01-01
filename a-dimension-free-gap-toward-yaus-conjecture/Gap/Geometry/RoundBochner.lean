module

public import Gap.Geometry.RoundBochnerScale

/-! # Integrated scalar Bochner formula at Ricci curvature one -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Geometry

variable {n : ℕ}

theorem integral_round_scale (hn : 0 < n) (F : Amb n → ℝ) :
    (∫ x, F x ∂round n) =
      (((Harmonic.sphereVolume n) univ)⁻¹).toReal *
        ∫ x, F (Real.sqrt (n : ℝ) • x) ∂Harmonic.sphereVolume n := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let e := (Homeomorph.smulOfNeZero r hr.ne' : Amb n ≃ₜ Amb n).toMeasurableEquiv
  rw [round_eq_map_sphereVolume]
  change (∫ x, F x ∂Measure.map e (((Harmonic.sphereVolume n) univ)⁻¹ •
    Harmonic.sphereVolume n)) = _
  rw [e.measurableEmbedding.integral_map, integral_smul_measure]
  rfl

/-- Integrated scalar Bochner formula on the actual ambient radius-√n sphere.
Both the squared Hessian and the squared gradient use probability area. -/
theorem round_bochner (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, hsSq (hessS f x) ∂round n) + (∫ x, ‖gradS f x‖ ^ 2 ∂round n) =
      ∫ x, lapS f x ^ 2 ∂round n := by
  let r := Real.sqrt (n : ℝ)
  let μ := Harmonic.sphereVolume n
  let V := fun y : Amb n => gradient f (r • y)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hV : ContDiff ℝ ∞ V := (contDiff_gradient hf).comp (contDiff_id.const_smul r)
  have hB := Hodge.integrated_oneForm_bochner hV
  have hμ : μ = (μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1) := by
    have hS : sphere (0 : Amb n) 1 = {x | ‖x‖ = 1} := by
      ext x
      exact mem_sphere_zero_iff_norm
    simp only [μ, Absorption.sphereMeasure, hS]
  change (∫ x, Hodge.covariantEnergy V x ∂(μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1)) +
    (n : ℝ) * (∫ x, ‖Hodge.radialTangentField V x‖ ^ 2 ∂(μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1)) =
    (∫ x, Hodge.exteriorEnergy V x ∂(μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1)) +
      ∫ x, sphereDivergence (Hodge.radialTangentField V) x ^ 2 ∂(μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1) at hB
  rw [← hμ] at hB
  have hUnit : ∀ᵐ x ∂μ, ‖x‖ = 1 := by
    rw [hμ]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun x hx =>
      mem_sphere_zero_iff_norm.mp hx
  have hCov : (fun x => Hodge.covariantEnergy V x) =ᵐ[μ]
      fun x => (n : ℝ) * hsSq (hessS f (r • x)) := by
    filter_upwards [hUnit] with x hx
    rw [Hodge.covariantEnergy, covariantDerivative_dilate hn hf hx,
      tensorNormSquared_eq_hsSq, hsSq_smul, hr]
  have hExt : (fun x => Hodge.exteriorEnergy V x) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hUnit] with x hx
    have hs : ‖r • x‖ = Real.sqrt (n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx, mul_one]
    rw [Hodge.exteriorEnergy, covariantDerivative_dilate hn hf hx, Hodge.alternatingNormSquared]
    have hswap (u v : Amb n) :
        ⟪u, (r • hessS f (r • x)) v⟫_ℝ = ⟪v, (r • hessS f (r • x)) u⟫_ℝ := by
      change ⟪u, r • hessS f (r • x) v⟫_ℝ = ⟪v, r • hessS f (r • x) u⟫_ℝ
      rw [real_inner_smul_right, real_inner_smul_right, ← hessS_symmetric hn hs hf u v,
        real_inner_comm]
    have hz (i j : Fin (n + 2)) :
        ⟪coordinateVector i, (r • hessS f (r • x)) (coordinateVector j)⟫_ℝ -
        ⟪coordinateVector j, (r • hessS f (r • x)) (coordinateVector i)⟫_ℝ = 0 :=
      sub_eq_zero.mpr (hswap _ _)
    change (1 / 2 : ℝ) * (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      (⟪coordinateVector i, (r • hessS f (r • x)) (coordinateVector j)⟫_ℝ -
      ⟪coordinateVector j, (r • hessS f (r • x)) (coordinateVector i)⟫_ℝ) ^ 2) = 0
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, mul_zero]
  have hGrad : (fun x => ‖Hodge.radialTangentField V x‖ ^ 2) =ᵐ[μ]
      fun x => ‖gradS f (r • x)‖ ^ 2 := by
    filter_upwards [hUnit] with x hx
    change ‖Hodge.radialTangentField (fun y : Amb n => gradient f (Real.sqrt (n : ℝ) • y)) x‖ ^ 2 = _
    rw [radial_gradient_scaled hn]
    change ‖gradS f (r • radialRetraction x)‖ ^ 2 = _
    rw [radialRetraction_eq_self_of_norm_eq_one hx]
  have hDiv : (fun x => sphereDivergence (Hodge.radialTangentField V) x ^ 2) =ᵐ[μ]
      fun x => (n : ℝ) * lapS f (r • x) ^ 2 := by
    filter_upwards [hUnit] with x hx
    rw [sphereDivergence_radial_eq_trace_covD, covariantDerivative_dilate hn hf hx,
      ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mul_pow, hr]
    rfl
  rw [integral_congr_ae hCov, integral_congr_ae hExt, integral_congr_ae hGrad,
    integral_congr_ae hDiv, integral_const_mul, integral_const_mul, integral_zero, zero_add,
    ← mul_add] at hB
  have hB' := mul_left_cancel₀ hn0 hB
  simp_rw [integral_round_scale hn]
  rw [← mul_add, hB']

end YauGap.Geometry
