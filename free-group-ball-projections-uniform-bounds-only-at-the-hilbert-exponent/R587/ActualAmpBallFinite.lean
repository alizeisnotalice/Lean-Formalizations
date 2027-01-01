module
public import R587.ActualAmpScalarExpectation
public import R587.ActualCircleBallMatrix
public import R587.ActualTracialTriangle
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {Γ:Type*}[Group Γ][DecidableEq Γ]{k:ℕ}

theorem groupVNCoeff_ext {X Y:GroupVNType Γ}(h:∀g:Γ,groupVNCoeffCLM g X=groupVNCoeffCLM g Y):X=Y:=by
  have hD:((X-Y:GroupVNType Γ):GroupOp Γ) deltaIdentity=0:=by
    apply lp.ext;funext g
    change groupVNCoeffCLM g (X-Y)=0
    rw [map_sub,h,sub_self]
  have hT:groupVectorTrace (star ((X-Y:GroupVNType Γ):GroupOp Γ)*((X-Y:GroupVNType Γ):GroupOp Γ))=0:=by
    rw [groupVectorTrace_star_mul,hD,norm_zero]
    simp
  have H:=groupVN_faithful _ (X-Y).property hT
  exact sub_eq_zero.mp (Subtype.ext H)

def ampGroupMode (g:Γ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)):
    CStarMatrix (Fin k) (Fin k) (GroupVNType Γ):=
  ampScalarExpectation (X*matrixUnitaryDiagonal (fun _=>groupLeftUnitary g⁻¹))*
      matrixUnitaryDiagonal (fun _=>groupLeftUnitary g)

theorem ampGroupMode_entry (g:Γ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))(i j:Fin k):
    ampGroupMode g X i j=groupVNCoeffCLM g (X i j)•(groupLeftUnitary g:GroupVNType Γ):=by
  unfold ampGroupMode
  rw [mul_matrixUnitaryDiagonal,ampScalarExpectation_entry,mul_matrixUnitaryDiagonal,smul_mul_assoc,one_mul]
  congr 1
  change groupVectorTrace ((X i j:GroupOp Γ)*leftRegular g⁻¹)=_
  rw [groupVectorTrace_eq_coeff]
  change ((X i j:GroupOp Γ) (leftRegular g⁻¹ deltaIdentity)) 1=_
  rw [leftRegular_deltaIdentity,groupVN_column _ (X i j).property,one_mul,inv_inv]
  rfl

theorem ampGroupMode_Lp (hk:0<k)(g:Γ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)){p:ℝ}(hp:1<p):
    freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (ampGroupMode g X) p≤
      freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=by
  let τ:=matrixTracialState (groupVNComplexTrace (Γ:=Γ)) hk
  let L:=matrixDiagonalUnitary (fun _:Fin k=>groupLeftUnitary g⁻¹)
  let R:=matrixDiagonalUnitary (fun _:Fin k=>groupLeftUnitary g)
  change freeTracialNorm τ.realTrace (ampScalarExpectation (X*(L:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ)))*(R:CStarMatrix (Fin k) (Fin k) (GroupVNType Γ))) p≤_
  rw [tracialNorm_mul_unitary τ _ R (by linarith:0<p)]
  apply (ampScalarExpectation_Lp hk _ hp).trans
  rw [tracialNorm_mul_unitary τ _ L (by linarith:0<p)]

theorem ballMatrix_modes (r N:ℕ)(X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))):
    ballMatrix r N X=∑g∈freeWordBall r N,ampGroupMode g X:=by
  apply CStarMatrix.ext
  intro i j
  apply groupVNCoeff_ext
  intro g
  rw [ballMatrix_entry,ballVN_coeff]
  have hsum: (∑a∈freeWordBall r N,ampGroupMode a X) i j=
      ∑a∈freeWordBall r N,ampGroupMode a X i j:=
    map_sum (matrixEntryCLM i j) _ _
  rw [hsum,map_sum]
  simp_rw [ampGroupMode_entry,map_smul,groupVNCoeffCLM_unitary,smul_eq_mul]
  by_cases hg:FreeGroup.norm g≤N
  · rw [if_pos hg,Finset.sum_eq_single_of_mem g ((mem_freeWordBall r N g).mpr hg)]
    · simp
    · intro b hb hbg;simp [Ne.symm hbg]
  · rw [if_neg hg]
    symm;apply Finset.sum_eq_zero
    intro b hb
    have H:g≠b:=fun e=>hg ((mem_freeWordBall r N g).mp (e.symm ▸ hb))
    simp [H]

theorem actual_ballMatrix_finite_bound (r N:ℕ)(hk:0<k)
    (X:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r))){p:ℝ}(hp:1<p):
    freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace (ballMatrix r N X) p≤
      ((freeWordBall r N).card:ℝ)*freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=by
  rw [ballMatrix_modes]
  apply (freeTracialNorm_finsetSum_le _ _ _ hp).trans
  calc
    _≤∑g∈freeWordBall r N,freeTracialNorm (matrixTracialState groupVNComplexTrace hk).realTrace X p:=
      Finset.sum_le_sum (fun g _=>ampGroupMode_Lp hk g X hp)
    _=_:=by simp

theorem actual_ballAmplifiedBounds_nonempty (r N:ℕ){p:ℝ}(hp:1<p):
    ((freeWordBall r N).card:ℝ)∈ballAmplifiedBounds r N p:=by
  refine ⟨Nat.cast_nonneg _,?_⟩
  intro k hk X hX
  let Y:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)):=ofMatrix (fun i j=>⟨X i j,hX i j⟩)
  change ampTracialLp p (actualAmplifiedBallProjection r N k (ampEntries Y))≤_*ampTracialLp p (ampEntries Y)
  rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<p),ampTraceHom_Lp hk _ (by linarith:0<p)]
  exact actual_ballMatrix_finite_bound r N hk Y hp

end R587
