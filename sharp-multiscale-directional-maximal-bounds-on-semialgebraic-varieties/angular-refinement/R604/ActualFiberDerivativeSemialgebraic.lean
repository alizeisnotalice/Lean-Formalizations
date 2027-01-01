module
public import R604.ActualDerivativeGraphExact

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem cadTuplePoint_scalarGraph {n:ℕ}(y:Ambient n)(t u:ℝ):
    cadTuplePoint y ![t,u]=concatAmbient y (scalarGraphPoint t u):=by
  unfold cadTuplePoint
  congr 1
  ext i
  fin_cases i <;> rfl

theorem cadTuplePoint_surj {n k:ℕ}(z:Ambient (n+k)):
    ∃y:Ambient n,∃v:Fin k→ℝ,cadTuplePoint y v=z:=by
  let y:Ambient n:=WithLp.toLp 2 (fun i=>z (Fin.castAdd k i))
  let v:Fin k→ℝ:=fun i=>z (Fin.natAdd n i)
  refine ⟨y,v,?_⟩
  ext i
  induction i using Fin.addCases <;> simp [cadTuplePoint_base,cadTuplePoint_suffix,y,v]

theorem parameterizedScalarGraph_tuple_exact {n:ℕ}{V:Set (Ambient n)}{a c:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (y:Ambient n)(t u:ℝ):cadTuplePoint y ![t,u]∈parameterizedScalarGraph V a c g↔y∈V∧t∈Ioo (a y) (c y)∧u=g y t:=by
  rw [cadTuplePoint_scalarGraph]
  constructor
  · rintro ⟨y',hy',s,hs,he⟩
    obtain ⟨hy,hP⟩:=concatAmbient_injective_pair he
    subst y'
    have hT:t=s:=congrArg (fun z:Ambient 2=>z 0) hP
    have hU:u=g y s:=congrArg (fun z:Ambient 2=>z 1) hP
    subst s
    exact ⟨hy',hs,hU⟩
  · rintro ⟨hy,ht,rfl⟩
    exact ⟨y,hy,t,ht,rfl⟩

def parameterizedDerivativeGraph {n:ℕ}(V:Set (Ambient n))(a c:Ambient n→ℝ)(g:Ambient n→ℝ→ℝ):Set (Ambient (n+3)):=
  {z|∃y∈V,∃t∈Ioo (a y) (c y),∃h:ℝ,HasDerivAt (g y) h t∧z=cadTuplePoint y ![t,g y t,h]}

theorem actual_parameterized_derivative_graph {n D:ℕ}{V:Set (Ambient n)}{a c:Ambient n→ℝ}{g:Ambient n→ℝ→ℝ}
    (hS:SemialgebraicComplexity D (parameterizedScalarGraph V a c g)):
    SemialgebraicComplexity (cadDerivativeBudget n D) (parameterizedDerivativeGraph V a c g):=by
  obtain ⟨b,hbS,hbD,hb⟩:=hS
  have hExact:∀y:Ambient n,∀t u:ℝ,b.holds (cadTuplePoint y ![t,u])↔y∈V∧t∈Ioo (a y) (c y)∧u=g y t:=by
    intro y t u
    change cadTuplePoint y ![t,u]∈b.denotation↔_
    rw [hb]
    exact parameterizedScalarGraph_tuple_exact y t u
  let B:=cadDerivativeGraphFormula b hbS hbD
  have hB:=cadDerivativeGraphFormula_bound b hbS hbD
  refine ⟨B,hB.1,hB.2,?_⟩
  ext z
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj z
  have hv:v=![v 0,v 1,v 2]:=by funext i;fin_cases i <;> rfl
  conv_lhs=>rw [hv]
  conv_rhs=>rw [hv]
  let t:=v 0
  let u:=v 1
  let h:=v 2
  change B.holds (cadTuplePoint y ![t,u,h])↔_
  unfold B
  rw [cadDerivativeGraphFormula_exact,hExact]
  constructor
  · rintro ⟨⟨hy,ht,hu⟩,H⟩
    refine ⟨y,hy,t,ht,h,?_,?_⟩
    · apply (actual_fiber_derivative_iff_polynomial ht).mpr
      intro eps heps
      obtain ⟨delta,hδ,hU⟩:=H eps heps
      refine ⟨delta,hδ,?_⟩
      intro s hs hst hDist
      rw [←hu]
      exact hU s (g y s) ⟨(hExact y s _).mpr ⟨hy,hs,rfl⟩,hst,hDist⟩
    · change cadTuplePoint y ![t,u,h]=_
      rw [hu]
  · rintro ⟨y',hy',t',ht',h',hDer,he⟩
    obtain ⟨hy,hV⟩:=concatAmbient_injective_pair he
    subst y'
    have hT:t=t':=congrArg (fun z:Ambient 3=>z 0) hV
    have hU:u=g y t':=congrArg (fun z:Ambient 3=>z 1) hV
    have hH:h=h':=congrArg (fun z:Ambient 3=>z 2) hV
    subst t' h'
    refine ⟨⟨hy',ht',hU⟩,?_⟩
    intro eps heps
    obtain ⟨delta,hδ,hW⟩:=(actual_fiber_derivative_iff_polynomial ht').mp hDer eps heps
    refine ⟨delta,hδ,?_⟩
    intro s z hz
    obtain ⟨_,hs,hzEq⟩:=(hExact y s z).mp hz.1
    rw [hzEq,hU]
    exact hW s hs hz.2.1 hz.2.2

end
end R604
