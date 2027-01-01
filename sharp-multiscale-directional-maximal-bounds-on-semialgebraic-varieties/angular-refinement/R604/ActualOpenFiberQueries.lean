module
public import R604.ActualFiberDerivativeOpenDomain

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
theorem cadGraphQuery_exact_open {n D E:ℕ}(a b:SAExpr (n+2))(haS:a.size≤D)(haD:a.degree≤D)(hbS:b.size≤E)(hbD:b.degree≤E)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraphOn V S g)(y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈S y):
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
    have hA:cadTuplePoint y ![t,u]∈parameterizedScalarGraphOn V S g:=ha ▸ hu.1
    rw [parameterizedScalarGraphOn_tuple_exact] at hA
    rw [hA.2.2] at hu
    exact hu.2
  · intro h
    refine ⟨g y t,?_⟩
    rw [hP]
    refine ⟨?_,h⟩
    change cadTuplePoint y ![t,g y t]∈a.denotation
    rw [ha]
    exact (parameterizedScalarGraphOn_tuple_exact y t _).mpr ⟨hy,ht,rfl⟩

theorem cadGraphDerivativeFormula_exact_open {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraphOn V S g)(y:Ambient n)(hy:y∈V)(t:ℝ)(hT:S y∈𝓝 t)(u h:ℝ):
    (cadDerivativeGraphFormula a hS hD).holds (cadTuplePoint y ![t,u,h])↔u=g y t∧HasDerivAt (g y) h t:=by
  have hA:∀s z:ℝ,a.holds (cadTuplePoint y ![s,z])↔y∈V∧s∈S y∧z=g y s:=by
    intro s z
    change cadTuplePoint y ![s,z]∈a.denotation↔_
    rw [ha]
    exact parameterizedScalarGraphOn_tuple_exact y s z
  rw [cadDerivativeGraphFormula_exact,hA]
  constructor
  · rintro ⟨⟨_,_,hu⟩,H⟩
    refine ⟨hu,(actual_fiber_derivative_iff_polynomial_open hT).mpr ?_⟩
    intro eps heps
    obtain ⟨delta,hδ,h⟩:=H eps heps
    refine ⟨delta,hδ,?_⟩
    intro s hs hst hDist
    rw [←hu]
    exact h s (g y s) ⟨(hA s _).mpr ⟨hy,hs,rfl⟩,hst,hDist⟩
  · rintro ⟨hu,hDer⟩
    refine ⟨⟨hy,mem_of_mem_nhds hT,hu⟩,?_⟩
    intro eps heps
    obtain ⟨delta,hδ,h⟩:=(actual_fiber_derivative_iff_polynomial_open hT).mp hDer eps heps
    refine ⟨delta,hδ,?_⟩
    intro s z hz
    obtain ⟨_,hs,hzEq⟩:=(hA s z).mp hz.1
    rw [hzEq,hu]
    exact h s hs hz.2.1 hz.2.2

theorem cadGraphDifferentiabilityQuery_exact_open {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraphOn V S g)(y:Ambient n)(hy:y∈V)(t:ℝ)(hT:S y∈𝓝 t):
    (cadGraphDifferentiabilityQuery a hS hD).holds (concatAmbient y (scalarPoint t))↔DifferentiableAt ℝ (g y) t:=by
  unfold cadGraphDifferentiabilityQuery
  rw [cadExistsFormula_exact]
  have he:concatAmbient y (scalarPoint t)=cadTuplePoint y ![t]:=by unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  constructor
  · rintro ⟨u,hu⟩
    unfold cadGraphDerivativeValueExists at hu
    rw [cadExistsFormula_exact] at hu
    obtain ⟨h,hh⟩:=hu
    rw [he,cadTuplePoint_append,cadTuplePoint_append] at hh
    have hV:Fin.lastCases h (Fin.lastCases u (![t]:Fin 1→ℝ))=![t,u,h]:=by funext i;fin_cases i <;> rfl
    rw [hV,cadGraphDerivativeFormula_exact_open a hS hD ha y hy t hT] at hh
    exact hh.2.differentiableAt
  · intro hd
    refine ⟨g y t,?_⟩
    unfold cadGraphDerivativeValueExists
    rw [cadExistsFormula_exact]
    refine ⟨deriv (g y) t,?_⟩
    rw [he,cadTuplePoint_append,cadTuplePoint_append]
    have hV:Fin.lastCases (deriv (g y) t) (Fin.lastCases (g y t) (![t]:Fin 1→ℝ))=![t,g y t,deriv (g y) t]:=by funext i;fin_cases i <;> rfl
    rw [hV,cadGraphDerivativeFormula_exact_open a hS hD ha y hy t hT]
    exact ⟨rfl,hd.hasDerivAt⟩

theorem cadUniformLogZeroQuery_exact_open {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ}(ha:a.denotation=parameterizedScalarGraphOn V S g)
    (y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈S y):
    (cadUniformLogZeroQuery a hS hD).holds (concatAmbient y (scalarPoint t))↔g y t=0:=by
  unfold cadUniformLogZeroQuery
  erw [cadGraphQuery_exact_open _ _ _ _ _ _ ha y hy t ht]
  change saEval (cadTupleVar (n:=n) (k:=2) 1) (cadTuplePoint y ![t,g y t])=0↔_
  rw [cadTupleVar_eval]
  rfl

end
end R604
