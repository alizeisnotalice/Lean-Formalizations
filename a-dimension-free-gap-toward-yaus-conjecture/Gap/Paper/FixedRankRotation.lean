module
public import Gap.Angular.TensorPowers
public import Gap.Geometry.RankThreeRotationHeat

@[expose] public noncomputable section
namespace YauGap.Geometry
set_option maxHeartbeats 2200000
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

abbrev FixedRank (n k:ℕ):=EuclideanSpace ℝ (Fin k→Fin (n+2))

variable {n k:ℕ}

def fixedRankAmbientMatrix (A:End n):Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  LinearMap.toMatrix e.toBasis e.toBasis A.toLinearMap

/-- Covariant tensor pullback: the ordered tensor power of the transpose.
The number of factors is genuinely arbitrary. -/
def fixedRankPullback (A:End n):FixedRank n k→L[ℝ]FixedRank n k:=
  let E:=EuclideanSpace.basisFun (Fin k→Fin (n+2)) ℝ
  (Matrix.toLin E.toBasis E.toBasis (orderedTensorPower k (fixedRankAmbientMatrix A).transpose)).toContinuousLinearMap

theorem fixedRankAmbientMatrix_mul (A B:End n):
    fixedRankAmbientMatrix (A*B)=fixedRankAmbientMatrix A*fixedRankAmbientMatrix B:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  exact map_mul (LinearMap.toMatrixAlgEquiv e.toBasis) A.toLinearMap B.toLinearMap

theorem fixedRankPullback_comp (A B:End n)(V:FixedRank n k):
    fixedRankPullback A (fixedRankPullback B V)=fixedRankPullback (B*A) V:=by
  let E:=EuclideanSpace.basisFun (Fin k→Fin (n+2)) ℝ
  change (Matrix.toLin E.toBasis E.toBasis (orderedTensorPower k (fixedRankAmbientMatrix A).transpose))
    ((Matrix.toLin E.toBasis E.toBasis (orderedTensorPower k (fixedRankAmbientMatrix B).transpose)) V)=_
  simp only [fixedRankPullback,ContinuousLinearMap.coe_coe]
  rw [fixedRankAmbientMatrix_mul,Matrix.transpose_mul,orderedTensorPower_mul]
  rw [Matrix.toLin_mul E.toBasis E.toBasis E.toBasis]
  rfl

theorem fixedRankPullback_one (V:FixedRank n k):fixedRankPullback (1:End n) V=V:=by
  simp [fixedRankPullback,fixedRankAmbientMatrix,orderedTensorPower_one,Matrix.toLin_one]

theorem fixedRankAmbientMatrix_apply (A:End n)(i j:Fin (n+2)):
    fixedRankAmbientMatrix A i j=⟪EuclideanSpace.basisFun (Fin (n+2)) ℝ i,
        A (EuclideanSpace.basisFun (Fin (n+2)) ℝ j)⟫_ℝ:=by
  simp only [fixedRankAmbientMatrix,LinearMap.toMatrix_apply,←OrthonormalBasis.repr_apply_apply]
  rfl

theorem fixedRankPullback_apply (A:End n)(V:FixedRank n k)(a:Fin k→Fin (n+2)):
    (fixedRankPullback A V).ofLp a=
      ∑ b,V.ofLp b*∏ j,fixedRankAmbientMatrix A (b j) (a j):=by
  let E:=EuclideanSpace.basisFun (Fin k→Fin (n+2)) ℝ
  have he:=Matrix.toLin_apply E.toBasis E.toBasis
    (orderedTensorPower k (fixedRankAmbientMatrix A).transpose) V
  -- Express the product in the actual Euclidean orthonormal coordinates.
  change (Matrix.toLin E.toBasis E.toBasis
    (orderedTensorPower k (fixedRankAmbientMatrix A).transpose) V).ofLp a=_
  rw [he]
  simp [E,orderedTensorPower,Matrix.mulVec,dotProduct,mul_comm,Pi.single_apply]

theorem fixedRankPullback_contDiff_param {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fun p:Amb n×End n=>fixedRankPullback p.2 (V (p.2 p.1))):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  intro a
  simp_rw [fixedRankPullback_apply]
  refine ContDiff.sum fun b _=>?_
  have hW:ContDiff ℝ ∞ (fun p:Amb n×End n=>V (p.2 p.1)):=
    hV.comp (contDiff_snd.clm_apply contDiff_fst)
  refine ((contDiff_euclidean.mp hW) b).mul (contDiff_prod fun j _=>?_ )
  simp only [fixedRankAmbientMatrix_apply]
  exact (contDiff_const (c:=e (b j))).inner ℝ (contDiff_snd.clm_apply contDiff_const)

def rotateFixedRank (g:TensorRotationGroup n)(V:Amb n→FixedRank n k)(x:Amb n):FixedRank n k:=
  fixedRankPullback (g:End n) (V ((g:End n) x))

def fixedRankRotationHeat (hn:0<n)(t:NNReal)(V:Amb n→FixedRank n k)(x:Amb n):FixedRank n k:=
  ∫g:TensorRotationGroup n,rotateFixedRank g V x ∂tensorHeatLaw n hn t

theorem fixedRankRotationHeat_contDiff (hn:0<n)(t:NNReal)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fixedRankRotationHeat hn t V):=
  (rotationHeat_compact_param hn t).smooth_integral
    (f:=fun x A=>fixedRankPullback A (V (A x))) (fixedRankPullback_contDiff_param hV)

end YauGap.Geometry
