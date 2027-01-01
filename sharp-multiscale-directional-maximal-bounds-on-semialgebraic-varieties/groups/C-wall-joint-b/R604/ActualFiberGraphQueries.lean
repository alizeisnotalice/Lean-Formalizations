module
public import R604.ActualFiberGraphSimpleAtom

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadGraphQuery {n D E:ℕ}(a b:SAExpr (n+2))(haS:a.size≤D)(haD:a.degree≤D)(hbS:b.size≤E)(hbD:b.degree≤E):SAExpr (n+1):=
  cadExistsFormula (.conj a b) (M:=D+E+1) (by simp [SAExpr.size];omega) (by simp [SAExpr.degree];omega)

theorem cadGraphQuery_bound {n D E:ℕ}(a b:SAExpr (n+2))(haS:a.size≤D)(haD:a.degree≤D)(hbS:b.size≤E)(hbD:b.degree≤E):
    (cadGraphQuery a b haS haD hbS hbD).size≤cadQEBudget (n+1) (D+E+1)∧
    (cadGraphQuery a b haS haD hbS hbD).degree≤cadQEBudget (n+1) (D+E+1):=cadExistsFormula_bound _ _ _

theorem cadGraphQuery_exact {n D E:ℕ}(a b:SAExpr (n+2))(haS:a.size≤D)(haD:a.degree≤D)(hbS:b.size≤E)(hbD:b.degree≤E)
    {V:Set (Ambient n)}{l r:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraph V l r g)(y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈Ioo (l y) (r y)):
    (cadGraphQuery a b haS haD hbS hbD).holds (concatAmbient y (scalarPoint t))↔
      b.holds (cadTuplePoint y ![t,g y t]):=by
  unfold cadGraphQuery
  rw [cadExistsFormula_exact]
  have he:concatAmbient y (scalarPoint t)=cadTuplePoint y ![t]:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  have hP:∀u:ℝ,concatAmbient (concatAmbient y (scalarPoint t)) (scalarPoint u)=cadTuplePoint y ![t,u]:=by
    intro u
    rw [he,cadTuplePoint_append]
    congr 1
    funext i;fin_cases i <;> rfl
  constructor
  · rintro ⟨u,hu⟩
    rw [hP] at hu
    change a.holds _∧b.holds _ at hu
    have hA:cadTuplePoint y ![t,u]∈parameterizedScalarGraph V l r g:=ha ▸ hu.1
    rw [parameterizedScalarGraph_tuple_exact] at hA
    rw [hA.2.2] at hu
    exact hu.2
  · intro h
    refine ⟨g y t,?_⟩
    rw [hP]
    refine ⟨?_,h⟩
    change cadTuplePoint y ![t,g y t]∈a.denotation
    rw [ha]
    exact (parameterizedScalarGraph_tuple_exact y t _).mpr ⟨hy,ht,rfl⟩

def cadSimpleAtomTest {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ):SAExpr (n+1):=
  .conj (.eqZero p) (.neg (.eqZero (cadFullPrefixPolynomial (Fin.last n) (cadLastDerivativeAtom p))))

theorem cadSimpleAtomTest_exact {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(y:Ambient n)(t:ℝ):
    (cadSimpleAtomTest p).holds (concatAmbient y (scalarPoint t))↔
      saEval p (concatAmbient y (scalarPoint t))=0∧
        (parameterPolynomialSpecialize (splitLastPolynomial p) y).derivative.eval t≠0:=by
  unfold cadSimpleAtomTest
  change saEval p _=0∧saEval (cadFullPrefixPolynomial (Fin.last n) (cadLastDerivativeAtom p)) _≠0↔_
  rw [cadFullPrefixDerivative_eval,cadEquationFiber,cadPrefixBefore_last,parameterBase_concat,concatAmbient_last]

theorem cadSimpleAtomTest_bound {n E:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(hp:p.totalDegree≤E):
    (cadSimpleAtomTest p).size≤2*(E+1)+4∧(cadSimpleAtomTest p).degree≤2*(E+1)+4:=by
  simp only [cadSimpleAtomTest,SAExpr.size,SAExpr.degree,max_le_iff]
  refine ⟨by omega,by omega,?_⟩
  exact (cadFullPrefixPolynomial_degree _ _).trans ((cadLastDerivativeAtom_degree _).trans (by omega))

end
end R604
