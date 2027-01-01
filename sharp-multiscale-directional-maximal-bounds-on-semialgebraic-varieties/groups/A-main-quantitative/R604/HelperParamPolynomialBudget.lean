module
public import R604.HelperParamGroupPrepared
public import R604.ActualUniformLogPolynomialBudgets
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def paramDerivativeBudgetPoly (m:ℕ):ℕ[X]:=(cadQEBudgetPoly (m+2)).comp (cadDerivativeBudgetPoly m)
theorem paramDerivativeBudgetPoly_eval (m D:ℕ):(paramDerivativeBudgetPoly m).eval D=paramDerivativeBudget m D:=by
  simp [paramDerivativeBudgetPoly,paramDerivativeBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadDerivativeBudgetPoly_eval]

def paramPivotQueryBudgetPoly (m:ℕ):ℕ[X]:=
  cadQEBudgetPoly (m+1)+(cadQEBudgetPoly (m+1)).comp (X+2)+(cadExistBlockBudgetPoly (m+1) 2).comp (2*X+4)
theorem paramPivotQueryBudgetPoly_eval (m D:ℕ):(paramPivotQueryBudgetPoly m).eval D=paramPivotQueryBudget m D:=by
  simp [paramPivotQueryBudgetPoly,paramPivotQueryBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,cadExistBlockBudgetPoly_eval]

def paramPivotQueryWidthPoly (m n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadUniformBooleanCutBudgetPoly m).comp (paramPivotQueryBudgetPoly m)
  1+Polynomial.C (Fintype.card (ParamPivotIndex n))*(B+1)+B
theorem paramPivotQueryWidthPoly_eval (m n D:ℕ):(paramPivotQueryWidthPoly m n).eval D=paramPivotQueryWidth m n D:=by
  simp [paramPivotQueryWidthPoly,paramPivotQueryWidth,Polynomial.eval_comp,cadUniformBooleanCutBudgetPoly_eval,paramPivotQueryBudgetPoly_eval]

def paramPivotQueryCountPoly (m n:ℕ):ℕ[X]:=
  Polynomial.C (Fintype.card (ParamPivotIndex n))*(paramPivotQueryBudgetPoly m)^2
theorem paramPivotQueryCountPoly_eval (m n D:ℕ):(paramPivotQueryCountPoly m n).eval D=paramPivotQueryCount m n D:=by
  simp [paramPivotQueryCountPoly,paramPivotQueryCount,paramPivotQueryBudgetPoly_eval]

def paramPivotCutWidthPoly (m n:ℕ):ℕ[X]:=
  let B:=cadUniformLogFormulaBudgetPoly m
  paramPivotQueryWidthPoly m n+(1+Polynomial.C (Fintype.card (Fin n))*(B+1)+B)+1
theorem paramPivotCutWidthPoly_eval (m n D:ℕ):(paramPivotCutWidthPoly m n).eval D=paramPivotCutWidth m n D:=by
  simp [paramPivotCutWidthPoly,paramPivotCutWidth,paramPivotQueryWidthPoly_eval,cadUniformLogFormulaBudgetPoly_eval]

def paramPivotCutCountPoly (m n:ℕ):ℕ[X]:=
  paramPivotQueryCountPoly m n+Polynomial.C (Fintype.card (Fin n))*cadUniformLogCardBudgetPoly m
theorem paramPivotCutCountPoly_eval (m n D:ℕ):(paramPivotCutCountPoly m n).eval D=paramPivotCutCount m n D:=by
  simp [paramPivotCutCountPoly,paramPivotCutCount,paramPivotQueryCountPoly_eval,cadUniformLogCardBudgetPoly_eval]

def paramZeroBranchBudgetPoly (m n:ℕ):ℕ[X]:=
  paramPivotCutWidthPoly m n+paramPivotQueryBudgetPoly m+1+
    Polynomial.C (Fintype.card (Fin n×Bool))*(paramPivotQueryBudgetPoly m+2)+3
theorem paramZeroBranchBudgetPoly_eval (m n D:ℕ):(paramZeroBranchBudgetPoly m n).eval D=paramZeroBranchBudget m n D:=by
  simp [paramZeroBranchBudgetPoly,paramZeroBranchBudget,paramPivotCutWidthPoly_eval,paramPivotQueryBudgetPoly_eval]

def paramBranchBudgetPoly (m n:ℕ):ℕ[X]:=
  paramPivotCutWidthPoly m n+paramPivotQueryBudgetPoly m+1+Polynomial.C n*(paramPivotQueryBudgetPoly m+1)+3
theorem paramBranchBudgetPoly_eval (m n D:ℕ):(paramBranchBudgetPoly m n).eval D=paramBranchBudget m n D:=by
  simp [paramBranchBudgetPoly,paramBranchBudget,paramPivotCutWidthPoly_eval,paramPivotQueryBudgetPoly_eval]

def paramRestrictedBudgetPoly (m n:ℕ):ℕ[X]:=X+paramBranchBudgetPoly m n+1
theorem paramRestrictedBudgetPoly_eval (m n D:ℕ):(paramRestrictedBudgetPoly m n).eval D=paramRestrictedBudget m n D:=by
  simp [paramRestrictedBudgetPoly,paramRestrictedBudget,paramBranchBudgetPoly_eval]

def paramNormalizeBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (m+2) 2).comp (2*paramRestrictedBudgetPoly m n+4)
theorem paramNormalizeBudgetPoly_eval (m n D:ℕ):(paramNormalizeBudgetPoly m n).eval D=paramNormalizeBudget m n D:=by
  simp [paramNormalizeBudgetPoly,paramNormalizeBudget,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,paramRestrictedBudgetPoly_eval]

def paramWeightBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly (m+2)).comp (paramRestrictedBudgetPoly m n+2)
theorem paramWeightBudgetPoly_eval (m n D:ℕ):(paramWeightBudgetPoly m n).eval D=paramWeightBudget m n D:=by
  simp [paramWeightBudgetPoly,paramWeightBudget,Polynomial.eval_comp,cadQEBudgetPoly_eval,paramRestrictedBudgetPoly_eval]

def paramChainExtendBudgetPoly (m n:ℕ):ℕ[X]:=
  let P:=paramDerivativeBudgetPoly m
  X+(paramBranchBudgetPoly m n).comp P+1+(paramNormalizeBudgetPoly m n).comp P+(paramWeightBudgetPoly m n).comp P
theorem paramChainExtendBudgetPoly_eval (m n D:ℕ):(paramChainExtendBudgetPoly m n).eval D=paramChainExtendBudget m n D:=by
  simp [paramChainExtendBudgetPoly,paramChainExtendBudget,Polynomial.eval_comp,paramDerivativeBudgetPoly_eval,paramBranchBudgetPoly_eval,paramNormalizeBudgetPoly_eval,paramWeightBudgetPoly_eval]

def paramTerminalBudgetPoly (m n:ℕ):ℕ[X]:=
  X+(paramZeroBranchBudgetPoly m n).comp (paramDerivativeBudgetPoly m)+1
theorem paramTerminalBudgetPoly_eval (m n D:ℕ):(paramTerminalBudgetPoly m n).eval D=paramTerminalBudget m n D:=by
  simp [paramTerminalBudgetPoly,paramTerminalBudget,Polynomial.eval_comp,paramZeroBranchBudgetPoly_eval,paramDerivativeBudgetPoly_eval]

def paramTreeDegreePoly (m n:ℕ):ℕ→ℕ[X]
  | 0 =>X
  | fuel+1 =>paramTerminalBudgetPoly m n+(paramTreeDegreePoly m n fuel).comp (paramChainExtendBudgetPoly m n)
theorem paramTreeDegreePoly_eval (m n fuel D:ℕ):(paramTreeDegreePoly m n fuel).eval D=paramTreeDegree m n fuel D:=by
  induction fuel generalizing D with
  | zero=>simp [paramTreeDegreePoly,paramTreeDegree]
  | succ fuel ih=>simp [paramTreeDegreePoly,paramTreeDegree,Polynomial.eval_comp,paramTerminalBudgetPoly_eval,paramChainExtendBudgetPoly_eval,ih]

def paramTreeCutWidthPoly (m n:ℕ):ℕ→ℕ[X]
  | 0 =>2
  | fuel+1 =>
    let B:ℕ[X]:=(paramTreeCutWidthPoly m n fuel).comp (paramChainExtendBudgetPoly m n)
    (paramPivotCutWidthPoly m n).comp (paramDerivativeBudgetPoly m)+(1+Polynomial.C (Fintype.card (Fin n×Bool))*(B+1)+B)+1
theorem paramTreeCutWidthPoly_eval (m n fuel D:ℕ):(paramTreeCutWidthPoly m n fuel).eval D=paramTreeCutWidth m n fuel D:=by
  induction fuel generalizing D with
  | zero =>simp [paramTreeCutWidthPoly,paramTreeCutWidth]
  | succ fuel ih =>simp [paramTreeCutWidthPoly,paramTreeCutWidth,Polynomial.eval_comp,paramChainExtendBudgetPoly_eval,
    paramPivotCutWidthPoly_eval,paramDerivativeBudgetPoly_eval,ih]

def paramTreeCutCountPoly (m n:ℕ):ℕ→ℕ[X]
  | 0 =>0
  | fuel+1 =>(paramPivotCutCountPoly m n).comp (paramDerivativeBudgetPoly m)+
    Polynomial.C (Fintype.card (Fin n×Bool))*(paramTreeCutCountPoly m n fuel).comp (paramChainExtendBudgetPoly m n)
theorem paramTreeCutCountPoly_eval (m n fuel D:ℕ):(paramTreeCutCountPoly m n fuel).eval D=paramTreeCutCount m n fuel D:=by
  induction fuel generalizing D with
  | zero =>simp [paramTreeCutCountPoly,paramTreeCutCount]
  | succ fuel ih =>simp [paramTreeCutCountPoly,paramTreeCutCount,Polynomial.eval_comp,paramChainExtendBudgetPoly_eval,
    paramPivotCutCountPoly_eval,paramDerivativeBudgetPoly_eval,ih]

def paramLogKPoly (m:ℕ):ℕ[X]:=20*(((paramDerivativeBudgetPoly m+1)^2)+1)^4
theorem paramLogKPoly_eval (m D:ℕ):(paramLogKPoly m).eval D=paramLogK m D:=by
  simp [paramLogKPoly,paramLogK,paramDerivativeBudgetPoly_eval]

def paramTreeWeightPoly (m n:ℕ):ℕ→ℕ[X]
  | 0 =>0
  | fuel+1 =>paramLogKPoly m+(paramTreeWeightPoly m n fuel).comp (paramChainExtendBudgetPoly m n)
theorem paramTreeWeightPoly_majorant (m n fuel D:ℕ)(K:ℝ)(hK:0≤K):
    paramTreeWeightBound m n fuel D K≤K+(((paramTreeWeightPoly m n fuel).eval D:ℕ):ℝ):=by
  induction fuel generalizing D K with
  | zero =>simp [paramTreeWeightPoly,paramTreeWeightBound]
  | succ fuel ih =>
    let L:ℝ:=((paramLogK m D:ℕ):ℝ)
    let P:ℝ:=(((paramTreeWeightPoly m n fuel).eval (paramChainExtendBudget m n D):ℕ):ℝ)
    have hL:0≤L:=by positivity
    have hP:0≤P:=by positivity
    rw [paramTreeWeightBound,←paramLogK_cast,paramTreeWeightPoly]
    simp only [Polynomial.eval_add,Polynomial.eval_comp,paramLogKPoly_eval,paramChainExtendBudgetPoly_eval,Nat.cast_add]
    change max K (paramTreeWeightBound m n fuel (paramChainExtendBudget m n D) (max K L))≤K+(L+P)
    apply max_le
    · linarith
    · apply (ih _ _ (hK.trans (le_max_left _ _))).trans
      have H:max K L≤K+L:=max_le (by linarith) (by linarith)
      linarith

def paramInitialTreeDegreePoly (m n:ℕ):ℕ[X]:=
  paramZeroBranchBudgetPoly m n+2+(paramTreeDegreePoly m n n).comp (paramNormalizeBudgetPoly m n)
theorem paramInitialTreeDegreePoly_eval (m n D:ℕ):(paramInitialTreeDegreePoly m n).eval D=paramInitialTreeDegree m n D:=by
  simp [paramInitialTreeDegreePoly,paramInitialTreeDegree,Polynomial.eval_comp,paramZeroBranchBudgetPoly_eval,paramTreeDegreePoly_eval,paramNormalizeBudgetPoly_eval]

def paramInitialTreeWidthPoly (m n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(paramTreeCutWidthPoly m n n).comp (paramNormalizeBudgetPoly m n)
  paramPivotCutWidthPoly m n+(1+Polynomial.C (Fintype.card (Fin n×Bool))*(B+1)+B)+1
theorem paramInitialTreeWidthPoly_eval (m n D:ℕ):(paramInitialTreeWidthPoly m n).eval D=paramInitialTreeWidth m n D:=by
  simp [paramInitialTreeWidthPoly,paramInitialTreeWidth,Polynomial.eval_comp,paramTreeCutWidthPoly_eval,paramNormalizeBudgetPoly_eval,paramPivotCutWidthPoly_eval]

def paramInitialTreeCountPoly (m n:ℕ):ℕ[X]:=
  paramPivotCutCountPoly m n+Polynomial.C (Fintype.card (Fin n×Bool))*(paramTreeCutCountPoly m n n).comp (paramNormalizeBudgetPoly m n)
theorem paramInitialTreeCountPoly_eval (m n D:ℕ):(paramInitialTreeCountPoly m n).eval D=paramInitialTreeCount m n D:=by
  simp [paramInitialTreeCountPoly,paramInitialTreeCount,Polynomial.eval_comp,paramPivotCutCountPoly_eval,paramTreeCutCountPoly_eval,paramNormalizeBudgetPoly_eval]

def paramInitialTreeWeightPoly (m n:ℕ):ℕ[X]:=
  1+(paramTreeWeightPoly m n n).comp (paramNormalizeBudgetPoly m n)
theorem paramInitialTreeWeightPoly_majorant (m n D:ℕ):paramInitialTreeWeight m n D≤(((paramInitialTreeWeightPoly m n).eval D:ℕ):ℝ):=by
  rw [paramInitialTreeWeight,paramInitialTreeWeightPoly]
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_comp,paramNormalizeBudgetPoly_eval,Nat.cast_add,Nat.cast_one]
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · exact paramTreeWeightPoly_majorant m n n (paramNormalizeBudget m n D) 1 (by norm_num)

def paramGroupCoordinateBudgetPoly (m n s:ℕ):ℕ[X]:=(cadExistBlockBudgetPoly (m+2) (s*n)).comp (X+2)
theorem paramGroupCoordinateBudgetPoly_eval (m n s D:ℕ):(paramGroupCoordinateBudgetPoly m n s).eval D=paramGroupCoordinateBudget m n s D:=by
  simp [paramGroupCoordinateBudgetPoly,paramGroupCoordinateBudget,Polynomial.eval_comp]

def paramJointTreeDegreePoly (m n s:ℕ):ℕ[X]:=(paramInitialTreeDegreePoly m n).comp (paramGroupCoordinateBudgetPoly m n s)
theorem paramJointTreeDegreePoly_eval (m n s D:ℕ):(paramJointTreeDegreePoly m n s).eval D=paramJointTreeDegree m n s D:=by
  simp [paramJointTreeDegreePoly,paramJointTreeDegree,Polynomial.eval_comp,paramInitialTreeDegreePoly_eval,paramGroupCoordinateBudgetPoly_eval]

def paramJointTreeWidthPoly (m n s:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(paramInitialTreeWidthPoly m n).comp (paramGroupCoordinateBudgetPoly m n s)
  cadUniformBooleanCutBudgetPoly m+(1+Polynomial.C s*(B+1)+B)+1+3+1
theorem paramJointTreeWidthPoly_eval (m n s D:ℕ):(paramJointTreeWidthPoly m n s).eval D=paramJointTreeWidth m n s D:=by
  simp [paramJointTreeWidthPoly,paramJointTreeWidth,Polynomial.eval_comp,cadUniformBooleanCutBudgetPoly_eval,paramInitialTreeWidthPoly_eval,paramGroupCoordinateBudgetPoly_eval]

def paramJointTreeCountPoly (m n s:ℕ):ℕ[X]:=
  X^2+Polynomial.C s*(paramInitialTreeCountPoly m n).comp (paramGroupCoordinateBudgetPoly m n s)+2
theorem paramJointTreeCountPoly_eval (m n s D:ℕ):(paramJointTreeCountPoly m n s).eval D=paramJointTreeCount m n s D:=by
  simp [paramJointTreeCountPoly,paramJointTreeCount,Polynomial.eval_comp,paramInitialTreeCountPoly_eval,paramGroupCoordinateBudgetPoly_eval]

def paramJointTreeWeightPoly (m n s:ℕ):ℕ[X]:=(paramInitialTreeWeightPoly m n).comp (paramGroupCoordinateBudgetPoly m n s)
theorem paramJointTreeWeightPoly_majorant (m n s D:ℕ):paramJointTreeWeight m n s D≤(((paramJointTreeWeightPoly m n s).eval D:ℕ):ℝ):=by
  rw [paramJointTreeWeight,paramJointTreeWeightPoly,Polynomial.eval_comp,paramGroupCoordinateBudgetPoly_eval]
  exact paramInitialTreeWeightPoly_majorant _ _ _

def paramJointRootBudgetPoly (m n s:ℕ):ℕ[X]:=(cadFiniteFiberGraphBudgetPoly m).comp (paramJointTreeWidthPoly m n s)
theorem paramJointRootBudgetPoly_eval (m n s D:ℕ):(paramJointRootBudgetPoly m n s).eval D=paramJointRootBudget m n s D:=by
  simp [paramJointRootBudgetPoly,paramJointRootBudget,Polynomial.eval_comp,paramJointTreeWidthPoly_eval]

def paramFinalPieceCountPoly (m n s:ℕ):ℕ[X]:=
  1+(paramJointRootBudgetPoly m n s)^2*Polynomial.C ((paramInitialTreeLeafCount n)^s)
theorem paramFinalPieceCountPoly_eval (m n s D:ℕ):(paramFinalPieceCountPoly m n s).eval D=paramFinalPieceCount m n s D:=by
  simp [paramFinalPieceCountPoly,paramFinalPieceCount,paramJointRootBudgetPoly_eval,pow_two]

def paramEndpointIntervalBudgetPoly (m:ℕ):ℕ[X]:=(cadExistBlockBudgetPoly (m+1) 2).comp (2*X+5)
theorem paramEndpointIntervalBudgetPoly_eval (m D:ℕ):(paramEndpointIntervalBudgetPoly m).eval D=paramEndpointIntervalBudget m D:=by
  simp [paramEndpointIntervalBudgetPoly,paramEndpointIntervalBudget,Polynomial.eval_comp,cadExistBlockBudgetPoly_eval]

def paramFinalPreparedDegreePoly (m n s:ℕ):ℕ[X]:=
  let D:=paramJointTreeDegreePoly m n s
  let E:=paramJointRootBudgetPoly m n s
  let B:ℕ[X]:=(paramEndpointIntervalBudgetPoly m).comp E
  E+1+Polynomial.C n*(D+B+2)+(D+B+1)
theorem paramFinalPreparedDegreePoly_eval (m n s D:ℕ):(paramFinalPreparedDegreePoly m n s).eval D=paramFinalPreparedDegree m n s D:=by
  simp [paramFinalPreparedDegreePoly,paramFinalPreparedDegree,paramPreparedBudget,paramLeafVectorBudget,Polynomial.eval_comp,
    paramJointTreeDegreePoly_eval,paramJointRootBudgetPoly_eval,paramEndpointIntervalBudgetPoly_eval,Nat.add_assoc]

def paramFinalPieceDegreePoly (m n s:ℕ):ℕ[X]:=
  X+paramJointTreeWidthPoly m n s+1+paramFinalPreparedDegreePoly m n s
theorem paramFinalPieceDegreePoly_eval (m n s D:ℕ):(paramFinalPieceDegreePoly m n s).eval D=paramFinalPieceDegree m n s D:=by
  simp [paramFinalPieceDegreePoly,paramFinalPieceDegree,paramJointTreeWidthPoly_eval,paramFinalPreparedDegreePoly_eval]

theorem paramNatPoly_eval_mono (P:ℕ[X]) {x y:ℕ}(h:x≤y):P.eval x≤P.eval y:=by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem paramFinalWeightMajorant (m n s D:ℕ):
    paramJointTreeWeight m n s D≤(((paramJointTreeWeightPoly m n s).eval ((paramFinalPieceDegreePoly m n s).eval D):ℕ):ℝ):=by
  apply (paramJointTreeWeightPoly_majorant m n s D).trans
  have hD:D≤(paramFinalPieceDegreePoly m n s).eval D:=by
    rw [paramFinalPieceDegreePoly_eval]
    unfold paramFinalPieceDegree
    omega
  exact_mod_cast paramNatPoly_eval_mono (paramJointTreeWeightPoly m n s) hD


/-- Unconditional fixed-variable polynomial quantitative preparation:
the actual arbitrary-parameter geometric construction and all finite
recursive complexity budgets are certified by these explicit natural
polynomials, including the true maximum-log-derivative constant. -/
theorem actual_group_preparation_polynomial (m n s:ℕ):
    GroupPreparationAvailable m n s
      (paramJointTreeWeightPoly m (n+1) s)
      (paramFinalPieceCountPoly m (n+1) s)
      (paramFinalPieceDegreePoly m (n+1) s):=by
  apply actual_group_preparation_from_poly_majorants
  · intro D; rw [paramFinalPieceCountPoly_eval]
  · intro D; rw [paramFinalPieceDegreePoly_eval]
  · exact paramFinalWeightMajorant m (n+1) s

end
end R604
