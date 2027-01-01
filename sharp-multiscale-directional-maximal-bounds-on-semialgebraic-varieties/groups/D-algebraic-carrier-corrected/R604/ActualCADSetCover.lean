module
public import R604.ActualCADQuantitativeBlock
public import R604.ActualPlanarDimensionZeroBranch

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

theorem actual_cad_bounded_set_cover {n M:ℕ}(a:SAExpr n)
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃L:Finset (SAExpr n),L.card≤cadBudget n M∧
      (∀A∈L,A.denotation.Nonempty∧IsPreconnected A.denotation∧
        A.denotation⊆a.denotation∧A.size≤cadBudget n M∧A.degree≤cadBudget n M)∧
      ∀x∈a.denotation,∃A∈L,x∈A.denotation:=by
  let s:=a.atoms.card
  let e:=Fintype.equivFin (↥a.atoms)
  let F:Fin s→MvPolynomial (Fin n) ℝ:=fun i=>(e.symm (Fin.cast (Fintype.card_coe _).symm i)).val
  have hs:s≤M:=a.atoms_card.trans hS
  have hF:∀i,(F i).totalDegree≤M:=fun i=>(a.atoms_degree _ (e.symm (Fin.cast (Fintype.card_coe _).symm i)).property).trans hD
  have hAtom:∀p∈a.atoms,∃i,F i=p:=by
    intro p hp
    refine ⟨Fin.cast (Fintype.card_coe _) (e ⟨p,hp⟩),?_⟩
    simp [F]
  obtain ⟨L,hCard,hProp,hCover⟩:=actual_cad_bounded_cover n M s hs F hF
  let S:=L.filter (fun A=>∃x∈A.denotation,a.holds x)
  refine ⟨S,(Finset.card_filter_le _ _).trans hCard,?_,?_⟩
  · intro A hA
    have ⟨hAL,x,hx,ha⟩:=Finset.mem_filter.mp hA
    have H:=hProp A hAL
    refine ⟨H.1.1,H.1.2.1,?_,H.2.1,H.2.2⟩
    intro y hy
    apply (a.holds_same_atom_signs x y ?_).mp ha
    intro p hp
    obtain ⟨i,hi⟩:=hAtom p hp
    rw [←hi]
    exact H.1.2.2 i x hx y hy
  · intro x hx
    obtain ⟨A,hA,ha⟩:=hCover x
    exact ⟨A,Finset.mem_filter.mpr ⟨hA,x,ha,hx⟩,ha⟩

def generalScalarCoordinate {n:ℕ}(i:Fin n):Fin 1↪Fin n:=
  ⟨fun _=>i,fun _ _ _=>Subsingleton.elim _ _⟩

theorem generalScalarCoordinate_eval {n:ℕ}(i:Fin n)(z:Ambient n):
    coordinateProjection (generalScalarCoordinate i) z=scalarPoint (z i):=by
  ext j
  rfl

theorem actual_dimZero_preconnected_subsingleton {n:ℕ}
    {Y U:Set (Ambient n)}(hDim:realDimensionLE Y 0)
    (hU:U⊆Y)(hC:IsPreconnected U):U.Subsingleton:=by
  intro x hx y hy
  ext i
  by_contra hne
  let f:Ambient n→ℝ:=fun z=>z i
  have hf:Continuous f:=(continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n=>ℝ))
  have hI:IsPreconnected (f '' U):=hC.image f hf.continuousOn
  have hfx:f x∈f '' U:=⟨x,hx,rfl⟩
  have hfy:f y∈f '' U:=⟨y,hy,rfl⟩
  have hLt:min (f x) (f y)<max (f x) (f y):=min_lt_max.mpr hne
  have hRange:Ioo (min (f x) (f y)) (max (f x) (f y))⊆f '' U:=by
    have hmin:min (f x) (f y)∈f '' U:=min_rec' (fun t=>t∈f '' U) hfx hfy
    have hmax:max (f x) (f y)∈f '' U:=max_rec' (fun t=>t∈f '' U) hfx hfy
    exact Ioo_subset_Icc_self.trans ((isPreconnected_iff_ordConnected.mp hI).out hmin hmax)
  let O: Set (Ambient 1):=(fun z:Ambient 1=>z 0) ⁻¹' Ioo (min (f x) (f y)) (max (f x) (f y))
  have hopen:IsOpen O:=isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1=>ℝ)))
  have hN:O.Nonempty:=by
    obtain ⟨t,ht⟩:=nonempty_Ioo.mpr hLt
    exact ⟨scalarPoint t,ht⟩
  have hSub:O⊆coordinateProjection (generalScalarCoordinate i) '' Y:=by
    intro z hz
    obtain ⟨u,hu,he⟩:=hRange hz
    refine ⟨u,hU hu,?_⟩
    rw [generalScalarCoordinate_eval]
    ext j
    have hj:j=0:=Subsingleton.elim _ _
    subst j
    exact he
  apply hDim 1 (by decide)
  refine ⟨generalScalarCoordinate i,?_⟩
  exact hN.mono (interior_maximal hSub hopen)

theorem actual_general_dimensionZero_branch_count {n D:ℕ}{Y:Set (Ambient n)}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y 0)(Q:MvPolynomial (Fin n) ℝ):
    let Z:={x∈Y|saEval Q x≠0}
    Finite (actualTopologicalComponents Z)∧
      Nat.card (actualTopologicalComponents Z)≤cadBudget n D:=by
  classical
  obtain ⟨a,ha,hd,he⟩:=hY
  obtain ⟨L,hCard,hProp,hCover⟩:=actual_cad_bounded_set_cover a ha hd
  let Z:={x∈Y|saEval Q x≠0}
  have select:∀z:Z,∃A:L,z.val∈A.val.denotation:=by
    intro z
    have hz:z.val∈a.denotation:=he ▸ z.property.1
    obtain ⟨A,hAL,hAZ⟩:=hCover z.val hz
    exact ⟨⟨A,hAL⟩,hAZ⟩
  choose r hr using select
  have hi:Function.Injective r:=by
    intro x y heq
    apply Subtype.ext
    have H:=hProp (r x).val (r x).property
    have hsub:(r x).val.denotation⊆Y:=he ▸ H.2.2.1
    apply actual_dimZero_preconnected_subsingleton hDim hsub H.2.1 (hr x)
    rw [heq]
    exact hr y
  haveI:Finite Z:=Finite.of_injective r hi
  have H:=actual_components_card_le_points Z
  refine ⟨H.1,H.2.trans ((Nat.card_le_card_of_injective r hi).trans ?_)⟩
  simpa [Nat.card_eq_fintype_card] using hCard

end
end R604
