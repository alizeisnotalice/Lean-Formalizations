module
public import R604.HelperParamChainTerminal

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def paramConstantScalarExpr {k:ℕ}(B:SAExpr k)(c:ℝ):SAExpr (k+1):=
  .conj (paramBaseLift B) (.eqZero (cadTupleVar (n:=k) (k:=1) 0-MvPolynomial.C c))

theorem paramConstantScalarExpr_exact {k:ℕ}(B:SAExpr k)(c:ℝ):
    ParamScalarFormula B.denotation (fun _=>c) (paramConstantScalarExpr B c):=by
  intro x z
  simp [paramConstantScalarExpr,SAExpr.holds,paramBaseLift_exact,saEval,cadTupleVar,cadTuplePoint_suffix,sub_eq_zero]
  intro _;rfl

theorem paramConstantScalarExpr_bound {k D:ℕ}(B:SAExpr k)(c:ℝ)(hS:B.size≤D)(hD:B.degree≤D):
    (paramConstantScalarExpr B c).size≤D+2∧(paramConstantScalarExpr B c).degree≤D+2:=by
  have hB:=paramBaseLift_bound B hS hD
  have H:(cadTupleVar (n:=k) (k:=1) 0-MvPolynomial.C c).totalDegree≤1:=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (by simp))
  unfold paramConstantScalarExpr
  simp only [SAExpr.size,SAExpr.degree]
  exact ⟨by omega,max_le (hB.2.trans (by omega)) (H.trans (by omega))⟩

def paramZeroNatural (n:ℕ)(hn:0<n):Fin n:=⟨0,hn⟩

def paramZeroUnit (n:ℕ)(hn:0<n)(i:Fin n):ℝ:=if i=paramZeroNatural n hn then 1 else 0

def ParamPivotData.initialZero {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(hn:0<n):ParamChainTerminal m n (paramZeroBranchBudget m n D+2) where
  b:=0
  P:={
    S:=P.zeroExpr.denotation
    X:=fun _ i _=>paramZeroUnit n hn i
    w:=fun _ _=>0
    pivot:=fun _=>paramZeroNatural n hn
    sign:=fun _=>1
    A:=fun _ i=>paramConstantScalarExpr P.zeroExpr (paramZeroUnit n hn i)
    W:=fun _=>.eqZero 0
    hAS:=fun _ _ i=>(paramConstantScalarExpr_bound P.zeroExpr (paramZeroUnit n hn i) P.zeroExpr_bound.1 P.zeroExpr_bound.2).1
    hAD:=fun _ _ i=>(paramConstantScalarExpr_bound P.zeroExpr (paramZeroUnit n hn i) P.zeroExpr_bound.1 P.zeroExpr_bound.2).2
    hA:=fun _ _ i=>paramConstantScalarExpr_exact P.zeroExpr _
    hWS:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    hWD:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    hW:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    hOpen:=P.zeroExpr_open
    hAnalytic:=fun _ _ i y t ht=>by unfold paramFiberFun; exact analyticAt_const
    hWeightAnalytic:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    sign_unit:=by simp
    pivot_value:=by simp [paramZeroUnit]
    coordinate_bound:=by intro j hj x hx i; unfold paramZeroUnit;split <;> norm_num
    weight_pos:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    deriv_eq:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
    K:=1
    hK:=le_rfl
    hRel:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  }
  last_constant:=by
    intro y a c hI
    refine ⟨WithLp.toLp 2 (paramZeroUnit n hn),?_⟩
    intro t ht
    rfl

theorem ParamPivotData.initialZero_scale {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (P:ParamPivotData m n D S f)(hn:0<n)(y:Ambient m)(t:ℝ)
    (ht:t∈paramFiber (P.initialZero hn).P.S y):
    curveCoordVector (fun j=>paramFiberFun (f j) y) t=0 • (P.initialZero hn).P.vector 0 y t:=by
  rw [zero_smul]
  ext i
  exact ((P.zeroExpr_exact y t).mp ht).2.2 i

end
end R604
