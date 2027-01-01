module

public import Gap.Geometry.RoundCovariantScale

/-! # Integrated one-form Bochner formula at Ricci curvature one -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory

namespace YauGap.Geometry

variable {n : ℕ}

theorem alternatingNormSquared_smul (a : ℝ) (T : End n) :
    Hodge.alternatingNormSquared (a • T) = a ^ 2 * Hodge.alternatingNormSquared T := by
  unfold Hodge.alternatingNormSquared
  have he (i j : Fin (n + 2)) :
      (⟪coordinateVector i, (a • T) (coordinateVector j)⟫_ℝ -
          ⟪coordinateVector j, (a • T) (coordinateVector i)⟫_ℝ) ^ 2 =
        a ^ 2 * (⟪coordinateVector i, T (coordinateVector j)⟫_ℝ -
          ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ) ^ 2 := by
    change (⟪coordinateVector i, a • T (coordinateVector j)⟫_ℝ -
          ⟪coordinateVector j, a • T (coordinateVector i)⟫_ℝ) ^ 2 = _
    simp only [real_inner_smul_right]
    ring
  simp_rw [he, ← Finset.mul_sum]
  ring

theorem round_oneForm_bochner (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, hsSq (covD Y x) ∂round n) + (∫ x, ‖Y x‖ ^ 2 ∂round n) =
      (∫ x, Hodge.alternatingNormSquared (covD Y x) ∂round n) +
        ∫ x, divS Y x ^ 2 ∂round n := by
  let r := Real.sqrt (n : ℝ)
  let μ := Harmonic.sphereVolume n
  let V := fun y : Amb n => Y (r • y)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hV : ContDiff ℝ ∞ V := hY.comp (contDiff_id.const_smul r)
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
  have ht (x : Amb n) (hx : ‖x‖ = 1) : ⟪Y (r • x), r • x⟫_ℝ = 0 := by
    apply hTan
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx, mul_one]
  have hCov : (fun x => Hodge.covariantEnergy V x) =ᵐ[μ]
      fun x => (n : ℝ) * hsSq (covD Y (r • x)) := by
    filter_upwards [hUnit] with x hx
    rw [Hodge.covariantEnergy, covariantDerivative_tangent_dilate hn hY hx (ht x hx),
      tensorNormSquared_eq_hsSq, hsSq_smul, hr]
  have hExt : (fun x => Hodge.exteriorEnergy V x) =ᵐ[μ]
      fun x => (n : ℝ) * Hodge.alternatingNormSquared (covD Y (r • x)) := by
    filter_upwards [hUnit] with x hx
    rw [Hodge.exteriorEnergy, covariantDerivative_tangent_dilate hn hY hx (ht x hx),
      alternatingNormSquared_smul, hr]
  have hGrad : (fun x => ‖Hodge.radialTangentField V x‖ ^ 2) =ᵐ[μ]
      fun x => ‖Y (r • x)‖ ^ 2 := by
    filter_upwards [hUnit] with x hx
    have hr₀ : r ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hn)
    have hy : ⟪x, V x⟫_ℝ = 0 := by
      have he := ht x hx
      rw [real_inner_smul_right] at he
      exact (real_inner_comm (V x) x).trans ((mul_eq_zero.mp he).resolve_left hr₀)
    rw [Hodge.radialTangentField_eq V hx hy]
  have hDiv : (fun x => sphereDivergence (Hodge.radialTangentField V) x ^ 2) =ᵐ[μ]
      fun x => (n : ℝ) * divS Y (r • x) ^ 2 := by
    filter_upwards [hUnit] with x hx
    rw [sphereDivergence_radial_eq_trace_covD, covariantDerivative_tangent_dilate hn hY hx (ht x hx),
      ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mul_pow, hr]
    rfl
  rw [integral_congr_ae hCov, integral_congr_ae hExt, integral_congr_ae hGrad,
    integral_congr_ae hDiv, integral_const_mul, integral_const_mul, integral_const_mul, ← mul_add, ← mul_add] at hB
  have hB' := mul_left_cancel₀ hn0 hB
  simp_rw [integral_round_scale hn]
  rw [← mul_add, ← mul_add, hB']

end YauGap.Geometry
