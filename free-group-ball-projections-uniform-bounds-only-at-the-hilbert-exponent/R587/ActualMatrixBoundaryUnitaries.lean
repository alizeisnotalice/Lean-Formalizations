module
public import R587.ActualCircleWordMass
public import R587.ActualTracialSpectralInvariance
public import R587.ActualAmplifiedTraceAlgebra
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]{k:ℕ}

def matrixUnitaryDiagonal (u:Fin k→unitary A):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (Matrix.diagonal (fun i=>(u i:A)))

theorem matrixUnitaryDiagonal_entry (u:Fin k→unitary A)(i j:Fin k):
    matrixUnitaryDiagonal u i j=if i=j then (u i:A) else 0:=rfl

theorem matrixUnitaryDiagonal_mul (u:Fin k→unitary A)(X:CStarMatrix (Fin k) (Fin k) A)(i j:Fin k):
    (matrixUnitaryDiagonal u*X) i j=(u i:A)*X i j:=by
  rw [CStarMatrix.mul_apply,Finset.sum_eq_single i]
  · rw [matrixUnitaryDiagonal_entry,if_pos rfl]
  · intro b hb hbi;rw [matrixUnitaryDiagonal_entry,if_neg (Ne.symm hbi),zero_mul]
  · simp

theorem mul_matrixUnitaryDiagonal (u:Fin k→unitary A)(X:CStarMatrix (Fin k) (Fin k) A)(i j:Fin k):
    (X*matrixUnitaryDiagonal u) i j=X i j*(u j:A):=by
  rw [CStarMatrix.mul_apply,Finset.sum_eq_single j]
  · rw [matrixUnitaryDiagonal_entry,if_pos rfl]
  · intro b hb hbi;rw [matrixUnitaryDiagonal_entry,if_neg hbi,mul_zero]
  · simp

def adjointUnitary (u:unitary A):unitary A := ⟨star (u:A),by
  constructor
  · rw [star_star];exact u.property.2
  · rw [star_star];exact u.property.1⟩

theorem star_matrixUnitaryDiagonal (u:Fin k→unitary A):
    star (matrixUnitaryDiagonal u)=matrixUnitaryDiagonal (fun i=>adjointUnitary (u i)):=by
  apply CStarMatrix.ext
  intro i j
  simp only [CStarMatrix.star_eq_conjTranspose,CStarMatrix.conjTranspose_apply,matrixUnitaryDiagonal_entry]
  by_cases h:i=j
  · subst j;simp [adjointUnitary]
  · simp [h,Ne.symm h]

def matrixDiagonalUnitary (u:Fin k→unitary A):unitary (CStarMatrix (Fin k) (Fin k) A):=
  ⟨matrixUnitaryDiagonal u,by
    constructor
    · rw [star_matrixUnitaryDiagonal]
      apply CStarMatrix.ext
      intro i j
      rw [matrixUnitaryDiagonal_mul,matrixUnitaryDiagonal_entry,CStarMatrix.one_apply]
      by_cases h:i=j
      · subst j;simp only [if_true];exact (u i).property.1
      · simp [h]
    · rw [star_matrixUnitaryDiagonal]
      apply CStarMatrix.ext
      intro i j
      rw [matrixUnitaryDiagonal_mul,matrixUnitaryDiagonal_entry,CStarMatrix.one_apply]
      by_cases h:i=j
      · subst j;simp only [if_true];exact (u i).property.2
      · simp [h]⟩

variable {Γ:Type*}[Group Γ][DecidableEq Γ]

theorem leftRegular_deltaIdentity (g:Γ):
    leftRegular g (deltaIdentity:GroupHilbert Γ)=deltaAt g:=by
  apply lp.ext;funext t
  rw [leftRegular_apply]
  unfold deltaIdentity deltaAt
  by_cases ht:t=g
  · subst t;rw [inv_mul_cancel];simp [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (fun h=>ht (inv_mul_eq_one.mp h).symm),lp.single_apply_ne _ _ _ ht]

theorem groupVNCoeffCLM_unitary_mul (a b g:Γ)(X:GroupVNType Γ):
    groupVNCoeffCLM g ((groupLeftUnitary a:GroupVNType Γ)*X*(groupLeftUnitary b:GroupVNType Γ))=
      groupVNCoeffCLM (a⁻¹*g*b⁻¹) X:=by
  change (leftRegular a ((X:GroupOp Γ) (leftRegular b deltaIdentity))) g=
    ((X:GroupOp Γ) deltaIdentity) (a⁻¹*g*b⁻¹)
  rw [leftRegular_apply,leftRegular_deltaIdentity,groupVN_column _ X.property]

theorem adjoint_groupLeftUnitary (g:Γ):
    adjointUnitary (groupLeftUnitary g)=groupLeftUnitary g⁻¹:=by
  apply Subtype.ext;apply Subtype.ext
  exact leftRegular_star g

end R587
