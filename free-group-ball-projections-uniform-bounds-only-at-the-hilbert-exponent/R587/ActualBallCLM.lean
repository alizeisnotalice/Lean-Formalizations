module
public import R587.ActualBallDual
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
set_option maxHeartbeats 1000000

def ballVNCLM (r N:ℕ):GroupVNType (RankFree r)→L[ℂ]GroupVNType (RankFree r):=
  ∑g∈freeWordBall r N,(groupVNCoeffCLM g).smulRight (groupLeftUnitary g:GroupVNType (RankFree r))

theorem ballVNCLM_apply (r N:ℕ)(X:GroupVNType (RankFree r)):
    ballVNCLM r N X=ballVN r N X:=by
  rw [ballVN_modes]
  simp [ballVNCLM]

def ballMatrixCLM (r N k:ℕ):CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))→L[ℂ]
    CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)) where
  toFun:=ballMatrix r N
  map_add' X Y:=by apply CStarMatrix.ext;intro i j;simp only [ballMatrix_entry,CStarMatrix.add_apply,←ballVNCLM_apply,map_add]
  map_smul' z X:=by apply CStarMatrix.ext;intro i j;simp only [ballMatrix_entry,CStarMatrix.smul_apply,←ballVNCLM_apply,map_smul,RingHom.id_apply]
  cont:=continuous_matrix_of_entries _ (fun i j=>by
    simp only [ballMatrix_entry,←ballVNCLM_apply]
    exact (ballVNCLM r N).continuous.comp (matrixEntryCLM i j).continuous)

end R587
