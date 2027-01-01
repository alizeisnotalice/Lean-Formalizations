module
public import R604.ActualLemma51Scalar
public import R604.ActualOpenFiberQueries
public import R604.ActualMarkerPairPredicate

@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def CurveScalarFormula (S:Set ℝ)(g:ℝ→ℝ)(A:SAExpr 2):Prop:=
  ∀t u,A.holds (scalarGraphPoint t u)↔t∈S∧u=g t

theorem curveScalarFormula_complexity {S:Set ℝ}{g:ℝ→ℝ}{D:ℕ}(A:SAExpr 2)
    (hS:A.size≤D)(hD:A.degree≤D)(hA:CurveScalarFormula S g A):
    SemialgebraicComplexity D (scalarGraphOn g S):=by
  refine ⟨A,hS,hD,?_⟩
  ext z
  rw [scalarGraphPoint_coordinates z]
  change A.holds (scalarGraphPoint (z 0) (z 1))↔_
  rw [hA]
  constructor
  · rintro ⟨ht,hu⟩
    exact ⟨z 0,ht,by rw [hu]⟩
  · rintro ⟨t,ht,h⟩
    have h₀:=congrArg (fun v:Ambient 2=>v 0) h
    have h₁:=congrArg (fun v:Ambient 2=>v 1) h
    change z 0=t at h₀
    change z 1=g t at h₁
    rw [h₀,h₁]
    exact ⟨ht,rfl⟩

theorem curveScalarFormula_of_complexity {S:Set ℝ}{g:ℝ→ℝ}{D:ℕ}
    (h:SemialgebraicComplexity D (scalarGraphOn g S)):
    ∃A:SAExpr 2,A.size≤D∧A.degree≤D∧CurveScalarFormula S g A:=by
  obtain ⟨A,hS,hD,hA⟩:=h
  refine ⟨A,hS,hD,fun t u=>?_⟩
  change scalarGraphPoint t u∈A.denotation↔_
  rw [hA]
  constructor
  · rintro ⟨v,hv,h⟩
    have h₀:=congrArg (fun z:Ambient 2=>z 0) h
    have h₁:=congrArg (fun z:Ambient 2=>z 1) h
    change t=v at h₀
    change u=g v at h₁
    rw [h₀]
    exact ⟨hv,h₁⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨t,ht,rfl⟩

def curveScalarDomainFormula {D:ℕ}(A:SAExpr 2)(hS:A.size≤D)(hD:A.degree≤D):SAExpr 1:=
  cadExistsFormula A hS hD

theorem curveScalarDomainFormula_exact {S:Set ℝ}{g:ℝ→ℝ}{D:ℕ}(A:SAExpr 2)
    (hS:A.size≤D)(hD:A.degree≤D)(hA:CurveScalarFormula S g A)(t:ℝ):
    (curveScalarDomainFormula A hS hD).holds (scalarPoint t)↔t∈S:=by
  unfold curveScalarDomainFormula
  rw [cadExistsFormula_exact]
  simp_rw [scalarGraphPoint_concat]
  simp_rw [show ∀u,A.holds (scalarGraphPoint t u)↔t∈S∧u=g t from hA t]
  exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨g t,h,rfl⟩⟩

def curveScalarRestriction (A:SAExpr 2)(a c:ℝ):SAExpr 2:=
  .conj A (.conj (.gtZero (MvPolynomial.X 0-MvPolynomial.C a)) (.gtZero (MvPolynomial.C c-MvPolynomial.X 0)))

theorem curveScalarRestriction_exact {g:ℝ→ℝ}{S:Set ℝ}(A:SAExpr 2)
    (hA:CurveScalarFormula S g A)(a c:ℝ):
    CurveScalarFormula (S∩Ioo a c) g (curveScalarRestriction A a c):=by
  intro t u
  change A.holds (scalarGraphPoint t u) ∧ 0<saEval (MvPolynomial.X 0-MvPolynomial.C a) (scalarGraphPoint t u) ∧
    0<saEval (MvPolynomial.C c-MvPolynomial.X 0) (scalarGraphPoint t u)↔_
  rw [hA t u]
  have hL:saEval (MvPolynomial.X 0-MvPolynomial.C a) (scalarGraphPoint t u)=t-a:=by simp [saEval,scalarGraphPoint]
  have hU:saEval (MvPolynomial.C c-MvPolynomial.X 0) (scalarGraphPoint t u)=c-t:=by simp [saEval,scalarGraphPoint]
  rw [hL,hU,sub_pos,sub_pos]
  change (t∈S∧u=g t)∧a<t∧t<c ↔ (t∈S∧a<t∧t<c)∧u=g t
  tauto

theorem curveScalarRestriction_bound {D:ℕ}(A:SAExpr 2)(hS:A.size≤D)(hD:A.degree≤D)(a c:ℝ):
    (curveScalarRestriction A a c).size≤D+4∧(curveScalarRestriction A a c).degree≤D+4:=by
  unfold curveScalarRestriction
  simp only [SAExpr.size,SAExpr.degree]
  exact ⟨by omega,max_le (hD.trans (by omega)) (max_le ((MvPolynomial.totalDegree_sub _ _).trans (by simp)) ((MvPolynomial.totalDegree_sub _ _).trans (by simp)))⟩

/-- A real coordinate function on an open semialgebraic interval has its
literal derivative graph by the existing epsilon-delta quantified
formula. Eliminate the original function value, not the derivative. -/
theorem actual_curve_scalar_derivative_formula {D:ℕ}{g:ℝ→ℝ}{S:Set ℝ}
    (A:SAExpr 2)(hS:A.size≤D)(hD:A.degree≤D)(hA:CurveScalarFormula S g A)
    (hOpen:IsOpen S)(hDiff:∀t∈S,DifferentiableAt ℝ g t):
    ∃B:SAExpr 2,B.size≤cadQEBudget 2 (cadDerivativeBudget 0 D)∧
      B.degree≤cadQEBudget 2 (cadDerivativeBudget 0 D)∧CurveScalarFormula S (deriv g) B:=by
  let V:Set (Ambient 0):=Set.univ
  let g':Ambient 0→ℝ→ℝ:=fun _=>g
  let S':Ambient 0→Set ℝ:=fun _=>S
  have hZero:∀t u:ℝ,cadTuplePoint (0:Ambient 0) ![t,u]=scalarGraphPoint t u:=by
    intro t u;ext i;fin_cases i <;> rfl
  have hP:A.denotation=parameterizedScalarGraphOn V S' g':=by
    ext z
    rw [scalarGraphPoint_coordinates z,←hZero]
    rw [parameterizedScalarGraphOn_tuple_exact,hZero]
    change A.holds (scalarGraphPoint (z 0) (z 1))↔(0:Ambient 0)∈V∧z 0∈S∧z 1=g (z 0)
    simpa [V] using hA (z 0) (z 1)
  let C:=cadDerivativeGraphFormula (n:=0) A hS hD
  have hC:=cadDerivativeGraphFormula_bound (n:=0) A hS hD
  let T:=C.subst (cadTupleSelect (n:=0) (k:=3) ![0,2,1])
  have hTS:T.size≤cadDerivativeBudget 0 D:=by simpa [T,SAExpr.subst_size] using hC.1
  have hTD:T.degree≤cadDerivativeBudget 0 D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree ![0,2,1]) _).trans (by simpa using hC.2)
  let B:=cadExistsFormula T hTS hTD
  have hB:=cadExistsFormula_bound T hTS hTD
  refine ⟨B,hB.1,hB.2,?_⟩
  intro t h
  have hT:∀u:ℝ,concatAmbient (scalarGraphPoint t h) (scalarPoint u)=cadTuplePoint (0:Ambient 0) ![t,h,u]:=by
    intro u
    rw [←hZero,cadTuplePoint_append]
    congr 1
    funext i;fin_cases i <;> rfl
  have hVec:∀u:ℝ,(![t,h,u]:Fin 3→ℝ)∘(![0,2,1]:Fin 3→Fin 3)=![t,u,h]:=by
    intro u;funext i;fin_cases i <;> rfl
  unfold B
  rw [cadExistsFormula_exact]
  simp_rw [hT,T,cadTupleSelectExpr_exact,hVec]
  constructor
  · rintro ⟨u,hu⟩
    have hAt: t∈S:=by
      unfold C at hu
      rw [cadDerivativeGraphFormula_exact] at hu
      rw [hZero,hA] at hu
      exact hu.1.1
    have hDer:HasDerivAt g h t:=(cadGraphDerivativeFormula_exact_open A hS hD hP 0 (mem_univ _) t (hOpen.mem_nhds hAt) u h).mp hu |>.2
    exact ⟨hAt,hDer.deriv.symm⟩
  · rintro ⟨ht,rfl⟩
    exact ⟨g t,(cadGraphDerivativeFormula_exact_open A hS hD hP 0 (mem_univ _) t (hOpen.mem_nhds ht) _ _).mpr ⟨rfl,(hDiff t ht).hasDerivAt⟩⟩

end
end R604
