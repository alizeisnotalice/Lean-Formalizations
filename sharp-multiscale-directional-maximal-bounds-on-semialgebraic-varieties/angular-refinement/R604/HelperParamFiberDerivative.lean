module
public import R604.HelperParamScalarRestriction
public import R604.ActualLemma51Uniform
public import R604.ActualFiberDifferentiabilityQuery

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def paramFiber {m:ℕ}(S:Set (Ambient (m+1)))(y:Ambient m):Set ℝ:={t|cadTuplePoint y ![t]∈S}

def paramFiberFun {m:ℕ}(f:Ambient (m+1)→ℝ)(y:Ambient m)(t:ℝ):ℝ:=f (cadTuplePoint y ![t])

theorem paramTuple_nested {m:ℕ}(y:Ambient m)(t z:ℝ):
    cadTuplePoint (cadTuplePoint y ![t]) ![z]=cadTuplePoint y ![t,z]:=by
  rw [paramTuple_one,cadTuplePoint_append]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem paramScalarFormula_fiber {m:ℕ}{S:Set (Ambient (m+1))}{f:Ambient (m+1)→ℝ}{A:SAExpr (m+2)}
    (hA:ParamScalarFormula S f A):
    A.denotation=parameterizedScalarGraphOn Set.univ (paramFiber S) (paramFiberFun f):=by
  ext x
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=2) x
  have hv:v=![v 0,v 1]:=by funext i;fin_cases i <;> rfl
  rw [hv,parameterizedScalarGraphOn_tuple_exact,←paramTuple_nested]
  change A.holds (cadTuplePoint (cadTuplePoint y ![v 0]) ![v 1])↔_
  rw [hA]
  simp [paramFiber,paramFiberFun]

def paramFiberDeriv {m:ℕ}(f:Ambient (m+1)→ℝ)(x:Ambient (m+1)):ℝ:=
  deriv (paramFiberFun f (parameterBase x)) (x (Fin.last m))

theorem paramFiberDeriv_at {m:ℕ}(f:Ambient (m+1)→ℝ)(y:Ambient m)(t:ℝ):
    paramFiberDeriv f (cadTuplePoint y ![t])=deriv (paramFiberFun f y) t:=by
  unfold paramFiberDeriv
  rw [paramTuple_one,parameterBase_concat,concatAmbient_last]

theorem actual_param_fiber_derivative_formula {m D:ℕ}{S:Set (Ambient (m+1))}{f:Ambient (m+1)→ℝ}
    (A:SAExpr (m+2))(hS:A.size≤D)(hD:A.degree≤D)(hA:ParamScalarFormula S f A)
    (hOpen:∀y,IsOpen (paramFiber S y))
    (hDiff:∀y t,t∈paramFiber S y→DifferentiableAt ℝ (paramFiberFun f y) t):
    ∃B:SAExpr (m+2),B.size≤cadQEBudget (m+2) (cadDerivativeBudget m D)∧
      B.degree≤cadQEBudget (m+2) (cadDerivativeBudget m D)∧ParamScalarFormula S (paramFiberDeriv f) B:=by
  have hP:=paramScalarFormula_fiber hA
  let C:=cadDerivativeGraphFormula A hS hD
  have hC:=cadDerivativeGraphFormula_bound A hS hD
  let T:=C.subst (cadTupleSelect (n:=m) (k:=3) ![0,2,1])
  have hTS:T.size≤cadDerivativeBudget m D:=by simpa [T,SAExpr.subst_size] using hC.1
  have hTD:T.degree≤cadDerivativeBudget m D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![0,2,1]) _).trans (by simpa using hC.2)
  let B:=cadExistsFormula T hTS hTD
  have hB:=cadExistsFormula_bound T hTS hTD
  refine ⟨B,hB.1,hB.2,?_⟩
  intro x h
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
  have hv:v=![v 0]:=by funext i;fin_cases i;rfl
  rw [hv,paramFiberDeriv_at,paramTuple_nested]
  let t:=v 0
  have hT:∀u:ℝ,concatAmbient (cadTuplePoint y ![t,h]) (scalarPoint u)=cadTuplePoint y ![t,h,u]:=by
    intro u
    rw [cadTuplePoint_append]
    congr 1
    funext i;fin_cases i <;> rfl
  have hVec:∀u:ℝ,(![t,h,u]:Fin 3→ℝ)∘(![0,2,1]:Fin 3→Fin 3)=![t,u,h]:=by
    intro u;funext i;fin_cases i <;> rfl
  change B.holds (cadTuplePoint y ![t,h])↔t∈paramFiber S y∧h=deriv (paramFiberFun f y) t
  unfold B
  rw [cadExistsFormula_exact]
  simp_rw [hT,T,cadTupleSelectExpr_exact,hVec]
  constructor
  · rintro ⟨u,hu⟩
    have hAt:t∈paramFiber S y:=by
      unfold C at hu
      rw [cadDerivativeGraphFormula_exact,←paramTuple_nested,hA] at hu
      exact hu.1.1
    have hDer:HasDerivAt (paramFiberFun f y) h t:=
      (cadGraphDerivativeFormula_exact_open A hS hD hP y (mem_univ _) t ((hOpen y).mem_nhds hAt) u h).mp hu |>.2
    exact ⟨hAt,hDer.deriv.symm⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨paramFiberFun f y t,(cadGraphDerivativeFormula_exact_open A hS hD hP y (mem_univ _) t ((hOpen y).mem_nhds ht) _ _).mpr ⟨rfl,(hDiff y t ht).hasDerivAt⟩⟩

end
end R604
