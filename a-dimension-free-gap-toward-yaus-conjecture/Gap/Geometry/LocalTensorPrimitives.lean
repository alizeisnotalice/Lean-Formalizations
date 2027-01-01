module

public import Gap.Geometry.LocalTensorVolumeBound
public import Gap.Recovery.RotationTimeKernel
public import Gap.Recovery.VectorHeatAdjoint

/-! # The actual heat primitives for the three local tensor sources -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

def localCurlPrimitive (hn : 0 < n) (t : ℝ) (P : Amb n → End n) (x : Amb n) : RankThree n :=
  ∫ r in 0..t, rankThreeRotationHeat hn (Real.toNNReal r) (roundCurlRankThree P) x

def localCurrentPrimitive (hn : 0 < n) (t : ℝ) (R : Amb n → Amb n) (x : Amb n) : Amb n :=
  ∫ r in 0..t, vectorRotationHeat hn (Real.toNNReal r) R x

def tensorCurvatureSource (P : Amb n → End n) (x : Amb n) : End n :=
  (n : ℝ)⁻¹ • (((n : ℝ)+1) • P x - roundTensorTrace P x • proj x)

def localCurvaturePrimitive (hn : 0 < n) (t : ℝ) (P : Amb n → End n) (x : Amb n) : End n :=
  ∫ r in 0..t, tensorRotationHeat hn (Real.toNNReal r) (tensorCurvatureSource P) x

theorem tensorCurvatureSource_smooth {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (tensorCurvatureSource P) :=
  ((hP.const_smul _).sub ((contDiff_roundTensorTrace hP).smul contDiff_proj)).const_smul _

theorem localCurlPrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (localCurlPrimitive hn t P) := by
  let R := roundCurlRankThree P
  let k : Amb n → End n → RankThree n := fun x A => rankThreePullback A (R (A x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    rankThreePullback_contDiff_param (roundCurlRankThree_contDiff hP)
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

theorem localCurrentPrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {R : Amb n → Amb n} (hR : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (localCurrentPrimitive hn t R) := by
  let k : Amb n → End n → Amb n := fun x A => A.adjoint (R (A x))
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationVector_contDiff_param hR
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

theorem localCurvaturePrimitive_smooth (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {P : Amb n → End n} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (localCurvaturePrimitive hn t P) := by
  let k : Amb n → End n → End n := fun x A => A.adjoint * tensorCurvatureSource P (A x) * A
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := rotationTensor_contDiff_param (tensorCurvatureSource_smooth hP)
  exact intervalIntegral_rotationHeat_contDiff hn ht hk

theorem localCurrentPrimitive_tangent (hn : 0 < n) (t : ℝ) {R : Amb n → Amb n}
    (hR : ContDiff ℝ ∞ R) (hT : ∀ x, ‖x‖ = Real.sqrt n → ⟪R x,x⟫_ℝ = 0) :
    ∀ x, ‖x‖ = Real.sqrt n → ⟪localCurrentPrimitive hn t R x,x⟫_ℝ = 0 := by
  intro x hx
  let Q := fun r : ℝ => vectorRotationHeat hn (Real.toNNReal r) R x
  let i : ℝ → ℝ × Amb n := fun r => (r,x)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hc : Continuous Q := (vectorRotationHeat_joint_continuous hn hR.continuous).comp hi
  let L := innerSL ℝ x
  rw [real_inner_comm]
  change L (∫ r in 0..t,Q r) = 0
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)]
  have hq (r : ℝ) : L (Q r) = 0 :=
    (real_inner_comm _ _).trans (vectorRotationHeat_tangent hn _ hR.continuous hT hx)
  simp_rw [hq,intervalIntegral.integral_zero]

theorem round_curvature_source_pair_pointwise {P W : Amb n → End n}
    (hTW : TangentRoundTensor W) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ⟪tensorCoordinates (tensorCurvatureSource P x),tensorCoordinates (W x)⟫_ℝ =
      curvatureTensorPair P W x := by
  have hp : (proj x).comp (W x) = W x := by
    ext1 u
    change proj x (W x u) = W x u
    have hz : ⟪x,W x u⟫_ℝ = 0 := (real_inner_comm _ _).trans ((hTW x hx).2 u)
    rw [proj_apply,hz,zero_smul,smul_zero,sub_zero]
  have ht : ⟪tensorCoordinates (proj x),tensorCoordinates (W x)⟫_ℝ = roundTensorTrace W x := by
    rw [real_inner_comm,tensor_inner_eq_trace _ _ (proj_inner_swap x),hp]
    rfl
  rw [tensorCurvatureSource,map_smul,map_sub,map_smul,map_smul,real_inner_smul_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,ht,curvatureTensorPair]
  ring

end YauGap.Geometry
