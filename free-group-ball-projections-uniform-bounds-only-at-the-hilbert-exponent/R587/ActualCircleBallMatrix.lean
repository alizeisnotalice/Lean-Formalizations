module
public import R587.ActualMatrixBoundaryUnitaries
@[expose] public section
noncomputable section
namespace R587
open CStarMatrix Set
open scoped CStarAlgebra ComplexOrder
variable {k:ℕ}

def ballVN (r N:ℕ)(X:GroupVNType (RankFree r)):GroupVNType (RankFree r):=
  ⟨actualBallProjection r N (X:GroupOp (RankFree r)),actualBallProjection_mem r N _⟩

theorem ballVN_coeff (r N:ℕ)(X:GroupVNType (RankFree r))(g:RankFree r):
    groupVNCoeffCLM g (ballVN r N X)=if FreeGroup.norm g≤N then groupVNCoeffCLM g X else 0:=
  actualBallProjection_coeff r N _ g

def ballMatrix (r N:ℕ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))):
    CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)):=
  ofMatrix (fun i j=>ballVN r N (X i j))

theorem ballMatrix_entry (r N:ℕ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)))(i j:Fin k):
    ballMatrix r N X i j=ballVN r N (X i j):=rfl

theorem ampEntries_ballMatrix (r N:ℕ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))):
    ampEntries (ballMatrix r N X)=actualAmplifiedBallProjection r N k (ampEntries X):=rfl

def circleLeftMark (N:ℕ)(i:Fin k):PaperGroup:=(FreeGroup.of targetY)^(N-(i.val+1))
def circleRightMark (j:Fin k):PaperGroup:=(FreeGroup.of targetY)^(j.val+1)
def circleMarkMatrix (N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN):CStarMatrix (Fin k) (Fin k) PaperVN:=
  matrixUnitaryDiagonal (fun i=>groupLeftUnitary (circleLeftMark N i))*X*
    matrixUnitaryDiagonal (fun j=>groupLeftUnitary (circleRightMark j))
def circleUnmarkMatrix (N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN):CStarMatrix (Fin k) (Fin k) PaperVN:=
  matrixUnitaryDiagonal (fun i=>groupLeftUnitary (circleLeftMark N i)⁻¹)*X*
    matrixUnitaryDiagonal (fun j=>groupLeftUnitary (circleRightMark j)⁻¹)

theorem circleMarkMatrix_coeff (N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN)(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (circleMarkMatrix N X i j)=
      groupVNCoeffCLM ((circleLeftMark N i)⁻¹*g*(circleRightMark j)⁻¹) (X i j):=by
  unfold circleMarkMatrix
  rw [mul_matrixUnitaryDiagonal,matrixUnitaryDiagonal_mul,groupVNCoeffCLM_unitary_mul]

theorem circleUnmarkMatrix_coeff (N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN)(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (circleUnmarkMatrix N X i j)=
      groupVNCoeffCLM (circleLeftMark N i*g*circleRightMark j) (X i j):=by
  unfold circleUnmarkMatrix
  rw [mul_matrixUnitaryDiagonal,matrixUnitaryDiagonal_mul,groupVNCoeffCLM_unitary_mul,inv_inv,inv_inv]

theorem circleMarkMatrix_norm (hk:0<k)(N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN){p:ℝ}(hp:0<p):
    freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (circleMarkMatrix N X) p=
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=by
  change freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace
      ((matrixDiagonalUnitary (fun i:Fin k=>groupLeftUnitary (circleLeftMark N i)):CStarMatrix (Fin k) (Fin k) PaperVN)*X*
        (matrixDiagonalUnitary (fun j:Fin k=>groupLeftUnitary (circleRightMark j)):CStarMatrix (Fin k) (Fin k) PaperVN)) p=_
  rw [tracialNorm_mul_unitary _ _ _ hp,tracialNorm_unitary_mul _ _ _ hp]

theorem circleUnmarkMatrix_norm (hk:0<k)(N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN){p:ℝ}(hp:0<p):
    freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (circleUnmarkMatrix N X) p=
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=by
  change freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace
      ((matrixDiagonalUnitary (fun i:Fin k=>groupLeftUnitary (circleLeftMark N i)⁻¹):CStarMatrix (Fin k) (Fin k) PaperVN)*X*
        (matrixDiagonalUnitary (fun j:Fin k=>groupLeftUnitary (circleRightMark j)⁻¹):CStarMatrix (Fin k) (Fin k) PaperVN)) p=_
  rw [tracialNorm_mul_unitary _ _ _ hp,tracialNorm_unitary_mul _ _ _ hp]

theorem circleMarkedBall_coeff (N:ℕ)(X:CStarMatrix (Fin k) (Fin k) PaperVN)(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (circleUnmarkMatrix N (ballMatrix 2 N (circleMarkMatrix N X)) i j)=
      if FreeGroup.norm (circleLeftMark N i*g*circleRightMark j)≤N then
        groupVNCoeffCLM g (X i j) else 0:=by
  rw [circleUnmarkMatrix_coeff,ballMatrix_entry,ballVN_coeff,circleMarkMatrix_coeff]
  congr 1
  congr 1
  group

theorem circleMarkedBall_support_selector {N:ℕ}(hN:k≤N)(i j:Fin k)(n:ℕ)(x:CircleTuple n):
    FreeGroup.norm (circleLeftMark N i*circleTupleGroupWord n x*circleRightMark j)≤N ↔
      (FreeGroup.norm (circleTupleGroupWord n x):ℤ)≤(i:ℤ)-(j:ℤ):=by
  have H:=circle_ball_selector hN i j (circleTupleWords n x)
  rw [mem_freeWordBall,circleMarkedWord_group] at H
  change FreeGroup.norm (circleLeftMark N i*circleTupleGroupWord n x*circleRightMark j)≤N ↔ _ at H
  rw [H,circleTupleGroupWord_norm,circleTupleWords_length n x,circleTupleDegree_length n x]
  omega

theorem circleMarkedBall_Z (M:ℕ)(hM:0<M)(hk:0<k){N:ℕ}(hN:k≤N)
    (S:Set ℝ)(hS:IsCompact S)(hne:S.Nonempty)(hs:S⊆Ico 0 (2*Real.pi))(i j:Fin k)(g:PaperGroup):
    groupVNCoeffCLM g (circleUnmarkMatrix N (ballMatrix 2 N (circleMarkMatrix N (physicalToeplitzMatrix S (circlePaperZ M hM)))) i j)=
      if (FreeGroup.norm g:ℤ)≤(i:ℤ)-(j:ℤ) then
        circlePaperWordCoeff M hM g*toeplitzScalarCoeff S ((i:ℤ)-(j:ℤ)-(FreeGroup.norm g:ℤ)) else 0:=by
  rw [circleMarkedBall_coeff,physicalToeplitzZ_coeff M hM hk S hS hne hs]
  by_cases hg:g∈range (circleTupleGroupWord (M^3))
  · obtain ⟨x,rfl⟩:=hg
    have H:=circleMarkedBall_support_selector hN i j (M^3) x
    split_ifs with ha hb hb <;> simp_all
  · rw [circlePaperWordCoeff_outside M hM hg,zero_mul]
    split_ifs <;> rfl

end R587
