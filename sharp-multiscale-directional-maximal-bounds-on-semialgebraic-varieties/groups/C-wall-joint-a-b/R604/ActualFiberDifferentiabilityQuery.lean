module
public import R604.ActualPreparedParameterizedLogder

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def cadGraphDerivativeValueExists {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+2):=
  cadExistsFormula (cadDerivativeGraphFormula a hS hD) (cadDerivativeGraphFormula_bound a hS hD).1 (cadDerivativeGraphFormula_bound a hS hD).2

theorem cadGraphDerivativeValueExists_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadGraphDerivativeValueExists a hS hD).size≤cadQEBudget (n+2) (cadDerivativeBudget n D)∧
    (cadGraphDerivativeValueExists a hS hD).degree≤cadQEBudget (n+2) (cadDerivativeBudget n D):=cadExistsFormula_bound _ _ _

def cadGraphDifferentiabilityQuery {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):SAExpr (n+1):=
  cadExistsFormula (cadGraphDerivativeValueExists a hS hD) (cadGraphDerivativeValueExists_bound a hS hD).1 (cadGraphDerivativeValueExists_bound a hS hD).2

theorem cadGraphDifferentiabilityQuery_bound {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D):
    (cadGraphDifferentiabilityQuery a hS hD).size≤cadQEBudget (n+1) (cadQEBudget (n+2) (cadDerivativeBudget n D))∧
    (cadGraphDifferentiabilityQuery a hS hD).degree≤cadQEBudget (n+1) (cadQEBudget (n+2) (cadDerivativeBudget n D)):=cadExistsFormula_bound _ _ _

theorem cadGraphDerivativeFormula_exact_actual {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{l r:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraph V l r g)(y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈Ioo (l y) (r y))(u h:ℝ):
    (cadDerivativeGraphFormula a hS hD).holds (cadTuplePoint y ![t,u,h])↔u=g y t∧HasDerivAt (g y) h t:=by
  have hA:∀s z:ℝ,a.holds (cadTuplePoint y ![s,z])↔y∈V∧s∈Ioo (l y) (r y)∧z=g y s:=by
    intro s z
    change cadTuplePoint y ![s,z]∈a.denotation↔_
    rw [ha]
    exact parameterizedScalarGraph_tuple_exact y s z
  rw [cadDerivativeGraphFormula_exact,hA]
  constructor
  · rintro ⟨⟨_,_,hu⟩,H⟩
    refine ⟨hu,(actual_fiber_derivative_iff_polynomial ht).mpr ?_⟩
    intro eps heps
    obtain ⟨delta,hδ,h⟩:=H eps heps
    refine ⟨delta,hδ,?_⟩
    intro s hs hst hDist
    rw [←hu]
    exact h s (g y s) ⟨(hA s _).mpr ⟨hy,hs,rfl⟩,hst,hDist⟩
  · rintro ⟨hu,hDer⟩
    refine ⟨⟨hy,ht,hu⟩,?_⟩
    intro eps heps
    obtain ⟨delta,hδ,h⟩:=(actual_fiber_derivative_iff_polynomial ht).mp hDer eps heps
    refine ⟨delta,hδ,?_⟩
    intro s z hz
    obtain ⟨_,hs,hzEq⟩:=(hA s z).mp hz.1
    rw [hzEq,hu]
    exact h s hs hz.2.1 hz.2.2

theorem cadGraphDifferentiabilityQuery_exact {n D:ℕ}(a:SAExpr (n+2))(hS:a.size≤D)(hD:a.degree≤D)
    {V:Set (Ambient n)}{l r:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (ha:a.denotation=parameterizedScalarGraph V l r g)(y:Ambient n)(hy:y∈V)(t:ℝ)(ht:t∈Ioo (l y) (r y)):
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
    rw [hV,cadGraphDerivativeFormula_exact_actual a hS hD ha y hy t ht] at hh
    exact hh.2.differentiableAt
  · intro hd
    refine ⟨g y t,?_⟩
    unfold cadGraphDerivativeValueExists
    rw [cadExistsFormula_exact]
    refine ⟨deriv (g y) t,?_⟩
    rw [he,cadTuplePoint_append,cadTuplePoint_append]
    have hV:Fin.lastCases (deriv (g y) t) (Fin.lastCases (g y t) (![t]:Fin 1→ℝ))=![t,g y t,deriv (g y) t]:=by funext i;fin_cases i <;> rfl
    rw [hV,cadGraphDerivativeFormula_exact_actual a hS hD ha y hy t ht]
    exact ⟨rfl,hd.hasDerivAt⟩

end
end R604
