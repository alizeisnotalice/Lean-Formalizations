module
public import Gap.Paper.FixedRankRotation

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000

variable {n k:ℕ}

theorem fixedRankAmbientMatrix_star (A:End n):
    fixedRankAmbientMatrix (star A)=(fixedRankAmbientMatrix A).transpose:=by
  ext i j
  rw [fixedRankAmbientMatrix_apply,Matrix.transpose_apply,fixedRankAmbientMatrix_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,real_inner_comm]

theorem fixedRankPullback_adjoint (A:End n):
    LinearMap.adjoint (fixedRankPullback (k:=k) A).toLinearMap=
      (fixedRankPullback (star A)).toLinearMap:=by
  let E:=EuclideanSpace.basisFun (Fin k→Fin (n+2)) ℝ
  change LinearMap.adjoint (Matrix.toLin E.toBasis E.toBasis
    (orderedTensorPower k (fixedRankAmbientMatrix A).transpose))=
      Matrix.toLin E.toBasis E.toBasis (orderedTensorPower k (fixedRankAmbientMatrix (star A)).transpose)
  rw [← Matrix.toLin_conjTranspose E E,Matrix.conjTranspose_eq_transpose_of_trivial,
    ←orderedTensorPower_transpose,fixedRankAmbientMatrix_star]

theorem fixedRankPullback_inner (g:TensorRotationGroup n)(V W:FixedRank n k):
    ⟪fixedRankPullback (g:End n) V,fixedRankPullback (g:End n) W⟫_ℝ=⟪V,W⟫_ℝ:=by
  have h:=LinearMap.adjoint_inner_right (fixedRankPullback (k:=k) (g:End n)).toLinearMap V
    (fixedRankPullback (g:End n) W)
  rw [fixedRankPullback_adjoint] at h
  change ⟪V,fixedRankPullback (star (g:End n)) (fixedRankPullback (g:End n) W)⟫_ℝ=_ at h
  rw [fixedRankPullback_comp,Unitary.mul_star_self_of_mem g.property,fixedRankPullback_one] at h
  exact h.symm

theorem fixedRankPullback_norm (g:TensorRotationGroup n)(V:FixedRank n k):
    ‖fixedRankPullback (g:End n) V‖=‖V‖:=by
  have h:=fixedRankPullback_inner g V V
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith only [h,norm_nonneg V,norm_nonneg (fixedRankPullback (g:End n) V)]

theorem rotateFixedRank_comp (g h:TensorRotationGroup n)(V:Amb n→FixedRank n k)(x:Amb n):
    rotateFixedRank g (rotateFixedRank h V) x=rotateFixedRank (h*g) V x:=by
  unfold rotateFixedRank
  rw [fixedRankPullback_comp]
  rfl

theorem rotateFixedRank_one (V:Amb n→FixedRank n k)(x:Amb n):rotateFixedRank 1 V x=V x:=by
  unfold rotateFixedRank
  change fixedRankPullback (1:End n) (V ((1:End n) x))=_
  simp [fixedRankPullback_one]

theorem rotateFixedRank_joint_continuous {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    Continuous (fun p:Amb n×TensorRotationGroup n=>rotateFixedRank p.2 V p.1):=by
  let I:Amb n×TensorRotationGroup n→Amb n×End n:=fun p=>(p.1,(p.2:End n))
  let W:Amb n×End n→FixedRank n k:=fun p=>fixedRankPullback p.2 (V (p.2 p.1))
  have hI:Continuous I:=continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hW:Continuous W:=(fixedRankPullback_contDiff_param hV).continuous
  change Continuous (W ∘ I)
  exact hW.comp hI

theorem fixedRankRotationHeat_joint_continuous (hn:0<n){V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    Continuous (fun p:ℝ×Amb n=>fixedRankRotationHeat hn (Real.toNNReal p.1) V p.2):=
  tensorHeatLaw_integral_joint_continuous hn (rotateFixedRank_joint_continuous hV)

@[simp] theorem fixedRankRotationHeat_zero (hn:0<n)(V:Amb n→FixedRank n k):
    fixedRankRotationHeat hn 0 V=V:=by
  funext x
  unfold fixedRankRotationHeat
  rw [tensorHeatLaw_zero hn,integral_dirac,rotateFixedRank_one]

end YauGap.Geometry
