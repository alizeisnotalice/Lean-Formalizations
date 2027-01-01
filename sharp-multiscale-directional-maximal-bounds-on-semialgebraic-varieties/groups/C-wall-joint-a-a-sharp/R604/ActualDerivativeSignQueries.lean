module
public import R604.ActualUniformMonotoneTranslation

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def cadDerivativeSignMatrix {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):SAExpr (n+3):=
  .conj (cadDerivativeGraphFormula A hS hD) (.gtZero (if positive then cadTupleVar 2 else -cadTupleVar 2))

theorem cadDerivativeSignMatrix_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):
    (cadDerivativeSignMatrix A hS hD positive).size≤cadDerivativeBudget n D+2∧(cadDerivativeSignMatrix A hS hD positive).degree≤cadDerivativeBudget n D+2:=by
  have H:=cadDerivativeGraphFormula_bound A hS hD
  simp only [cadDerivativeSignMatrix,SAExpr.size,SAExpr.degree,max_le_iff]
  refine ⟨by omega,by omega,?_⟩
  cases positive <;> simp [cadTupleVar_degree] <;> exact (cadTupleVar_degree _).trans (by omega)

def cadDerivativeSignProjectValue {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):SAExpr (n+2):=
  cadExistsFormula (cadDerivativeSignMatrix A hS hD positive) (cadDerivativeSignMatrix_bound A hS hD positive).1 (cadDerivativeSignMatrix_bound A hS hD positive).2

theorem cadDerivativeSignProjectValue_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):
    (cadDerivativeSignProjectValue A hS hD positive).size≤cadQEBudget (n+2) (cadDerivativeBudget n D+2)∧(cadDerivativeSignProjectValue A hS hD positive).degree≤cadQEBudget (n+2) (cadDerivativeBudget n D+2):=cadExistsFormula_bound _ _ _

def cadDerivativeSignQuery {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):SAExpr (n+1):=
  cadExistsFormula (cadDerivativeSignProjectValue A hS hD positive) (cadDerivativeSignProjectValue_bound A hS hD positive).1 (cadDerivativeSignProjectValue_bound A hS hD positive).2

def cadDerivativeSignQueryBudget (n D:ℕ):ℕ:=cadQEBudget (n+1) (cadQEBudget (n+2) (cadDerivativeBudget n D+2))

theorem cadDerivativeSignQuery_bound {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool):
    (cadDerivativeSignQuery A hS hD positive).size≤cadDerivativeSignQueryBudget n D∧(cadDerivativeSignQuery A hS hD positive).degree≤cadDerivativeSignQueryBudget n D:=cadExistsFormula_bound _ _ _

theorem cadDerivativeSignQuery_exact {n D:ℕ}(A:SAExpr (n+2))(hS:A.size≤D)(hD:A.degree≤D)(positive:Bool)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:A.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V)(t:ℝ)(hT:S y∈𝓝 t)(hg:DifferentiableAt ℝ (g y) t):
    (cadDerivativeSignQuery A hS hD positive).holds (concatAmbient y (scalarPoint t))↔(if positive then 0<deriv (g y) t else deriv (g y) t<0):=by
  unfold cadDerivativeSignQuery
  rw [cadExistsFormula_exact]
  have he:concatAmbient y (scalarPoint t)=cadTuplePoint y ![t]:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  have hEq:∀u h:ℝ,(cadDerivativeSignMatrix A hS hD positive).holds (concatAmbient (concatAmbient (concatAmbient y (scalarPoint t)) (scalarPoint u)) (scalarPoint h))↔
      (u=g y t∧HasDerivAt (g y) h t)∧(if positive then 0<h else h<0):=by
    intro u h
    rw [he,cadTuplePoint_append,cadTuplePoint_append]
    have hV:Fin.lastCases h (Fin.lastCases u (![t]:Fin 1→ℝ))=![t,u,h]:=by funext i;fin_cases i <;> rfl
    rw [hV]
    unfold cadDerivativeSignMatrix
    simp only [SAExpr.holds,cadGraphDerivativeFormula_exact_open A hS hD ha y hy t hT]
    cases positive <;> simp [cadTupleVar,saEval,cadTuplePoint_suffix,map_neg]
  constructor
  · rintro ⟨u,hu⟩
    unfold cadDerivativeSignProjectValue at hu
    rw [cadExistsFormula_exact] at hu
    obtain ⟨h,hh⟩:=hu
    have H:=(hEq u h).mp hh
    rw [H.1.2.deriv]
    exact H.2
  · intro H
    refine ⟨g y t,?_⟩
    unfold cadDerivativeSignProjectValue
    rw [cadExistsFormula_exact]
    exact ⟨deriv (g y) t,(hEq _ _).mpr ⟨⟨rfl,hg.hasDerivAt⟩,H⟩⟩

end
end R604
