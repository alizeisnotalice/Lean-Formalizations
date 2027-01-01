module
public import R604.PublicPaperVocabulary
public import R604.ActualCADInduction

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

theorem SAExpr.holds_same_atom_signs {n:ℕ}(a:SAExpr n)(x y:Ambient n)
    (h:∀p∈a.atoms,sameRealSign (saEval p x) (saEval p y)):
    a.holds x↔a.holds y:=by
  induction a with
  | truth|falsity=>simp [SAExpr.holds]
  | eqZero p=>
    have H:=h p (Finset.mem_singleton_self _)
    exact ⟨sameRealSign_zero_right H,sameRealSign_zero_right (sameRealSign_symm H)⟩
  | gtZero p=>exact (h p (Finset.mem_singleton_self _)).2
  | neg a ih=>exact not_congr (ih h)
  | conj a b ia ib|disj a b ia ib=>
    have ha:=ia (fun p hp=>h p (Finset.mem_union_left _ hp))
    have hb:=ib (fun p hp=>h p (Finset.mem_union_right _ hp))
    simp only [SAExpr.holds,ha,hb]

-- Source declaration relocated unchanged to PublicPaperVocabulary: cadQEBudget

/-- Genuine quantitative one-variable elimination in an arbitrary number of
retained real coordinates. The bound is a polynomial in the input
syntax/degree bound for each fixed retained dimension. Every parameter
is covered by actual connected sign cells, including nullification strata. -/
theorem actual_cad_quantitative_existential {n M:ℕ}(a:SAExpr (n+1))
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃b:SAExpr n,b.size≤cadQEBudget n M∧b.degree≤cadQEBudget n M∧
      ∀y:Ambient n,b.holds y↔∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  let s:=a.atoms.card
  let e:=Fintype.equivFin (↥a.atoms)
  let F:Fin s→MvPolynomial (Fin (n+1)) ℝ:=fun i=>(e.symm (Fin.cast (Fintype.card_coe _).symm i)).val
  have hs:s≤M:=a.atoms_card.trans hS
  have hF:∀i,(F i).totalDegree≤M:=fun i=>(a.atoms_degree _ (e.symm (Fin.cast (Fintype.card_coe _).symm i)).property).trans hD
  have hAtom:∀p∈a.atoms,∃i,F i=p:=by
    intro p hp
    refine ⟨Fin.cast (Fintype.card_coe _) (e ⟨p,hp⟩),?_⟩
    simp [F]
  let I:=CADProjectionIndex s M
  let Q:=cadProjectionBudget M
  let P:Fin (Fintype.card I)→MvPolynomial (Fin n) ℝ:=
    fun j=>cadProjectionFamily (D:=M) F ((Fintype.equivFin I).symm j)
  have hP:∀i,(P i).totalDegree≤Q:=by
    intro i
    exact (cadProjectionFamily_degree F hF _).trans (by unfold Q cadProjectionBudget;omega)
  obtain ⟨L,hLcard,hLprop,hLcover⟩:=actual_cad_bounded_cover n Q _ (cadProjectionBudget_card hs) P hP
  let B:=cadBudget n Q
  have hCell:∀A∈L,CADCellInvariant (cadProjectionFamily (D:=M) F) A:=by
    intro A hA
    have H:=(hLprop A hA).1
    refine ⟨H.1,H.2.1,?_⟩
    intro i x hx y hy
    simpa [P] using H.2.2 ((Fintype.equivFin I) i) x hx y hy
  have hConst:∀A∈L,∀x∈A.denotation,∀y∈A.denotation,
    (∃t:ℝ,a.holds (concatAmbient x (scalarPoint t)))↔
    (∃t:ℝ,a.holds (concatAmbient y (scalarPoint t))):=by
    intro A hA x hx y hy
    obtain ⟨G,hGcard,hGprop,hGcover⟩:=actual_cad_lift_one_base A F hF (hCell A hA)
    have H:∀u v:Ambient n,u∈A.denotation→v∈A.denotation→
      (∃t:ℝ,a.holds (concatAmbient u (scalarPoint t)))→
      (∃t:ℝ,a.holds (concatAmbient v (scalarPoint t))):=by
      intro u v hu hv h
      obtain ⟨t,ht⟩:=h
      obtain ⟨K,hK,hkt⟩:=hGcover u t hu
      have H:=hGprop K hK
      obtain ⟨r,hr⟩:=(H.2.2.2 v).mpr hv
      refine ⟨r,(a.holds_same_atom_signs _ _ ?_).mp ht⟩
      intro p hp
      obtain ⟨i,hi⟩:=hAtom p hp
      rw [←hi]
      exact H.1.2.2 i _ hkt _ hr
    exact ⟨H x y hx hy,H y x hy hx⟩
  let S:=L.filter (fun A=>∃y∈A.denotation,∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)))
  let b:=SAExpr.orList S.toList
  have hSc:S.card≤B:=(Finset.card_filter_le _ _).trans hLcard
  have Hb:=SAExpr.orList_bound S.toList (S:=B) (D:=B) (fun A hA=>
    (hLprop A (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).1).2)
  refine ⟨b,?_,?_,?_⟩
  · change (SAExpr.orList S.toList).size≤1+B*(B+1)
    have Hlen:S.toList.length≤B:=by simpa using hSc
    exact Hb.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ Hlen) _)
  · apply Hb.2.trans
    change B≤1+B*(B+1)
    nlinarith
  · intro y
    unfold b
    rw [SAExpr.orList_exact]
    constructor
    · rintro ⟨A,hA,hy⟩
      obtain ⟨hAL,x,hx,ht⟩:=Finset.mem_filter.mp (Finset.mem_toList.mp hA)
      exact (hConst A hAL x hx y hy).mp ht
    · intro hy
      obtain ⟨A,hA,h⟩:=hLcover y
      exact ⟨A,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hA,y,h,hy⟩),h⟩

theorem actual_cad_quantitative_universal {n M:ℕ}(a:SAExpr (n+1))
    (hS:a.size≤M)(hD:a.degree≤M):
    ∃b:SAExpr n,b.size≤cadQEBudget n (M+1)+1∧b.degree≤cadQEBudget n (M+1)+1∧
      ∀y:Ambient n,b.holds y↔∀t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  obtain ⟨b,hb1,hb2,hb⟩:=actual_cad_quantitative_existential (n:=n) (M:=M+1) (.neg a)
    (by simp [SAExpr.size];omega) (by simpa [SAExpr.degree] using hD.trans (Nat.le_succ M))
  refine ⟨.neg b,by simp [SAExpr.size];omega,by simp [SAExpr.degree];omega,?_⟩
  intro y
  simp only [SAExpr.holds,hb,not_exists,not_not]

end
end R604
