module

public import Gap.Moving.BochnerBridge
public import Gap.Core.RoundVolume
public import YauGap.Hodge.SphereScalar
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory

namespace YauGap.Moving

open YauGap.Geometry YauGap.Hodge YauGap.Limit YauGap.Harmonic

variable {n : ℕ}

theorem contDiff_lapS {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lapS f) := by
  change ContDiff ℝ ∞ (fun x => traceFiber n (hessS f x))
  exact (traceFiber n).contDiff.comp (contDiff_roundHess hf)

theorem continuous_tensorNormSquared {T : Amb n → End n} (hT : Continuous T) :
    Continuous (fun x => tensorNormSquared (T x)) := by
  unfold tensorNormSquared
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_const.inner (hT.clm_apply continuous_const)).pow 2

theorem tensorNormSquared_smul (r : ℝ) (T : End n) :
    tensorNormSquared (r • T) = r^2 * tensorNormSquared T := by
  unfold tensorNormSquared
  change (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
    ⟪coordinateVector i, r • T (coordinateVector j)⟫_ℝ^2) = _
  simp only [real_inner_smul_right, mul_pow, Finset.mul_sum]

theorem norm_sq_le_tensorNormSquared (T : End n) : ‖T‖^2 ≤ tensorNormSquared T := by
  let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  let M := LinearMap.toMatrix e.toBasis e.toBasis T.toLinearMap
  have hM := Matrix.l2_opNorm_le_frobenius_norm M
  have hOp : (open scoped Matrix.Norms.L2Operator in ‖M‖) = ‖T‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearEquiv.trans_apply]
    simp only [M, e, Matrix.toLin_toMatrix]
    rfl
  have hEntry (i j : Fin (n + 2)) : M i j = ⟪coordinateVector i, T (coordinateVector j)⟫_ℝ := by
    change LinearMap.toMatrix e.toBasis e.toBasis T.toLinearMap i j = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rfl
  have hF :
      (open scoped Matrix.Norms.Frobenius in ‖M‖) = Real.sqrt (tensorNormSquared T) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp only [tensorNormSquared, hEntry, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hOp, hF] at hM
  have hs := pow_le_pow_left₀ (norm_nonneg _) hM 2
  rwa [Real.sq_sqrt (tensorNormSquared_nonneg T)] at hs

/-- Scalar Bochner identity for the physical probability sphere of radius
`√n`. Its Ricci coefficient is exactly one. -/
theorem round_bochner_identity (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, tensorNormSquared (hessS f x) ∂round n) +
      (∫ x, ‖gradS f x‖ ^ 2 ∂round n) = ∫ x, lapS f x ^ 2 ∂round n := by
  let F : Amb n → ℝ := fun x => f (Real.sqrt n • x)
  have hscale : ContDiff ℝ ∞ (fun y : Amb n => Real.sqrt n • y) :=
    (Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).contDiff
  have hF : ContDiff ℝ ∞ F := hf.comp hscale
  have hU := unit_bochner_identity hF
  have hvol : sphereVolume n = (μHE[n + 1] : Measure (Amb n)).restrict (sphere 0 1) := by
    have he := map_roundVolume n
    rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet] at he
    exact he.symm
  simp only [← hvol] at hU
  have hL : (∫ x, (unitDivergence (unitGrad F) x)^2 ∂sphereVolume n) =
      ∫ x, (n * lapS f (Real.sqrt n • x))^2 ∂sphereVolume n := by
    apply integral_congr_ae
    rw [hvol]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
    exact congrArg (fun z : ℝ => z^2) (unitLap_dilation hn hf (by simpa using hx))
  have hH : (∫ x, tensorNormSquared (unitHess F x) ∂sphereVolume n) =
      (n : ℝ)^2 * ∫ x, tensorNormSquared (hessS f (Real.sqrt n • x)) ∂sphereVolume n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change tensorNormSquared (unitHess (fun y => f (Real.sqrt n • y)) x) = _
      rw [unitHess_dilation hn hf, tensorNormSquared_smul])
  have hG : (∫ x, ‖unitGrad F x‖^2 ∂sphereVolume n) =
      n * ∫ x, ‖gradS f (Real.sqrt n • x)‖^2 ∂sphereVolume n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change ‖unitGrad (fun y => f (Real.sqrt n • y)) x‖^2 = _
      rw [unitGrad_dilation hn, norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)])
  rw [hL, hH, hG] at hU
  simp_rw [mul_pow, integral_const_mul] at hU
  have hU' : (∫ x, tensorNormSquared (hessS f (Real.sqrt n • x)) ∂sphereVolume n) +
      (∫ x, ‖gradS f (Real.sqrt n • x)‖^2 ∂sphereVolume n) =
      ∫ x, lapS f (Real.sqrt n • x)^2 ∂sphereVolume n := by
    have hn' : (n : ℝ)^2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn'
    rw [mul_add]
    simpa only [pow_two, mul_assoc] using hU
  rw [integral_round n _ (continuous_tensorNormSquared (contDiff_roundHess hf).continuous),
    integral_round n (fun x => ‖gradS f x‖^2) ((contDiff_roundGrad hf).continuous.norm.pow 2),
    integral_round n (fun x => lapS f x^2) ((contDiff_lapS hf).continuous.pow 2), ← mul_add, hU']

end YauGap.Moving
