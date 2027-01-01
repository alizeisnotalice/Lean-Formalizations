module
public import R604.ActualCADTriangularPartition
public import R604.ActualCADSemialgebraicPreparation

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

theorem actual_cad_triangular_set_partition {n M:ℕ}(a:SAExpr n)
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃L:Finset (SAExpr n),L.card≤cadBudget n M∧
      (∀A∈L,A.denotation.Nonempty∧IsPreconnected A.denotation∧
        A.denotation⊆a.denotation∧Nonempty (CADTriangularChart A.denotation (cadBudget n M))∧A.size≤cadBudget n M∧A.degree≤cadBudget n M)∧
      (∀x∈a.denotation,∃A∈L,x∈A.denotation)∧
      (∀A∈L,∀B∈L,∀x:Ambient n,A.holds x→B.holds x→A=B):=by
  let s:=a.atoms.card
  let e:=Fintype.equivFin (↥a.atoms)
  let F:Fin s→MvPolynomial (Fin n) ℝ:=fun i=>(e.symm (Fin.cast (Fintype.card_coe _).symm i)).val
  have hs:s≤M:=a.atoms_card.trans hS
  have hF:∀i,(F i).totalDegree≤M:=fun i=>(a.atoms_degree _ (e.symm (Fin.cast (Fintype.card_coe _).symm i)).property).trans hD
  have hAtom:∀p∈a.atoms,∃i,F i=p:=by
    intro p hp
    refine ⟨Fin.cast (Fintype.card_coe _) (e ⟨p,hp⟩),?_⟩
    simp [F]
  obtain ⟨L,hCard,hProp,hCover,hUnique⟩:=actual_cad_triangular_bounded_partition n M s hs F hF
  let S:=L.filter (fun A=>∃x∈A.denotation,a.holds x)
  refine ⟨S,(Finset.card_filter_le _ _).trans hCard,?_,?_,?_⟩
  · intro A hA
    have ⟨hAL,x,hx,ha⟩:=Finset.mem_filter.mp hA
    have H:=hProp A hAL
    refine ⟨H.1.1,H.1.2.1,?_,H.2.1,H.2.2.1,H.2.2.2⟩
    intro y hy
    apply (a.holds_same_atom_signs x y ?_).mp ha
    intro p hp
    obtain ⟨i,hi⟩:=hAtom p hp
    rw [←hi]
    exact H.1.2.2 i x hx y hy
  · intro x hx
    obtain ⟨A,hA,ha⟩:=hCover x
    exact ⟨A,Finset.mem_filter.mpr ⟨hA,x,ha,hx⟩,ha⟩

  · intro A hA B hB x hx hy
    exact hUnique A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1 x hx hy

/-- Actual fixed-dimensional semialgebraic preparation: each chart is
open in its true free coordinate dimension, analytic, has exact
coordinate inverse, and has explicit polynomial quantifier-free
complexity bounds for both the cell and its free domain. -/
theorem actual_cad_triangular_partition_preparation {n D a:ℕ}{Y:Set (Ambient n)}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y a):
    ∃L:Finset (SAExpr n),L.card≤cadBudget n D∧
      (∀A∈L,A.denotation⊆Y∧A.denotation.Nonempty∧IsPreconnected A.denotation∧
        A.size≤cadBudget n D∧A.degree≤cadBudget n D∧
        ∃C:CADTriangularChart A.denotation (cadBudget n D),C.chart.m≤a∧
          SemialgebraicComplexity (cadExistBlockBudget C.chart.m n (cadBudget n D+2*C.chart.m+2)) C.chart.U)∧
      (∀x∈Y,∃A∈L,x∈A.denotation)∧
      (∀A∈L,∀B∈L,∀x:Ambient n,A.holds x→B.holds x→A=B):=by
  obtain ⟨b,hb,hd,he⟩:=hY
  obtain ⟨L,hL,hProp,hCover,hUnique⟩:=actual_cad_triangular_set_partition b hb hd
  refine ⟨L,hL,?_,?_,hUnique⟩
  · intro A hA
    obtain ⟨hN,hC,hSub,⟨X⟩,hS,hD⟩:=hProp A hA
    have hYsub:A.denotation⊆Y:=by rw [←he];exact hSub
    exact ⟨hYsub,hN,hC,hS,hD,X,X.chart.dimension_le_of_subset hYsub hDim,
      X.chart.domain_quantitative ⟨A,hS,hD,rfl⟩⟩
  · intro x hx
    exact hCover x (he.symm▸hx)

end
end R604
