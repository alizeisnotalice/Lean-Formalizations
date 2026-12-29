module
public import R532.CFJLZTel.Roster

@[expose] public section
namespace R532.CFJLZSelection
open Set Finset R532.Decoupling
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def telCut (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ)(I:FrequencyNode)(r:ℕ):ℂ:=
  χ r (telParentAt T I r).2

theorem telCut_parent (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ){I J:FrequencyNode}(h:T.ancestor I J):
    telCut T χ I J.1=χ J.1 J.2:=by rw [telCut,telParentAt_eq T h]

theorem telCut_consistent (T:BetaFrequencyTree)(χ:ℕ → ℕ → ℂ){I J:FrequencyNode}
    (h:T.ancestor I J){r:ℕ}(hr:J.1≤r):telCut T χ I r=telCut T χ J r:=by
  have ha:=T.ancestor_trans h (telParentAt_ancestor T J hr)
  have he:=telParentAt_eq T ha
  unfold telCut
  exact congrArg (fun Q:FrequencyNode=>χ r Q.2) he

/-- Every generated descendant term carries its actual raw interval sum
and exactly the strict ancestors on its path up to the selected root. -/
theorem tel_desc_term_data (T:BetaFrequencyTree)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):
    ∀r k (e:TreeErrorTerm),e∈descendantTerms (telTree T) F χ r k →
      T.ancestor e.node (r,k) ∧
      e.cutoff=χ e.node.1 e.node.2 ∧
      e.value=rawTree (telTree T) F e.node.1 e.node.2 ∧
      (∀a∈e.strictAncestors,∃q:ℕ,e.node.1<q∧q≤r∧a=telCut T χ e.node q) ∧
      (∀q:ℕ,e.node.1<q→q≤r→telCut T χ e.node q∈e.strictAncestors):=by
  intro r
  induction r with
  | zero=>
    intro k e he
    have h:e=⟨(0,k),χ 0 k,[],F k⟩:=by simpa only [descendantTerms,List.mem_singleton] using he
    subst e
    exact ⟨T.ancestor_refl _,rfl,rfl,by simp,by intro q hq hq'; simp at hq hq';omega⟩
  | succ r ih=>
    intro k e he
    simp only [descendantTerms,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_map] at he
    rcases he with he|⟨j,hj,e',he',rfl⟩
    · subst e
      exact ⟨T.ancestor_refl _,rfl,rfl,by simp,by simp⟩
    · change j<T.branching at hj
      have h:=ih (T.child k j) e' he'
      have hA:=T.ancestor_trans h.1 (telChild_ancestor T r k j hj)
      refine ⟨hA,h.2.1,h.2.2.1,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨r+1,by change e'.node.1<r+1; have:=h.1.1;omega,le_rfl,(telCut_parent T χ hA).symm⟩
        · obtain ⟨q,hq,hq',hEq⟩:=h.2.2.2.1 a ha
          exact ⟨q,hq,hq'.trans (Nat.le_succ _),hEq⟩
      · intro q hq hq'
        by_cases he:q=r+1
        · subst q
          exact List.mem_cons.mpr (Or.inl (telCut_parent T χ hA))
        · exact List.mem_cons.mpr (Or.inr (h.2.2.2.2 q hq (by omega)))

/-- Root-first ancestor terms carry the prefix preceding their own
entry, not an artificial list of cutoffs. -/
theorem tel_anc_term_prefix (a:ℂ)(xs:List (ℕ × ℕ × ℂ))(e:TreeErrorTerm)
    (he:e∈ancestorTerms a xs):
    ∃(ys zs:List (ℕ × ℕ × ℂ))(x:ℕ × ℕ × ℂ),
      xs=ys++x::zs ∧ e.node=(x.1,x.2.1) ∧ e.cutoff=x.2.2 ∧ e.value=a ∧
        e.strictAncestors=ys.map (fun t=>t.2.2):=by
  induction xs generalizing e with
  | nil=>simp [ancestorTerms] at he
  | cons x xs ih=>
    obtain ⟨r,k,c⟩:=x
    simp only [ancestorTerms,List.mem_cons,List.mem_map] at he
    rcases he with he|⟨e',he',rfl⟩
    · subst e
      exact ⟨[],xs,(r,k,c),rfl,rfl,rfl,rfl,rfl⟩
    · obtain ⟨ys,zs,x,h1,h2,h3,h4,h5⟩:=ih e' he'
      exact ⟨(r,k,c)::ys,zs,x,by rw [h1];rfl,h2,h3,h4,by simp only [List.map_cons,h5]⟩

theorem telAncTriples_mem (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (χ:ℕ → ℕ → ℂ)(x:ℕ × ℕ × ℂ):
    x∈telAncTriples T P χ ↔
      T.validNode (x.1,x.2.1)∧P≠(x.1,x.2.1)∧T.ancestor P (x.1,x.2.1)∧x.2.2=χ x.1 x.2.1:=by
  constructor
  · intro hx
    obtain ⟨I,hI,rfl⟩:=List.mem_map.mp hx
    exact ⟨((telAncRoster_mem T P I hP).mp hI).1,
      ((telAncRoster_mem T P I hP).mp hI).2.1,
      ((telAncRoster_mem T P I hP).mp hI).2.2,rfl⟩
  · rintro ⟨hI,hn,h,hχ⟩
    exact List.mem_map.mpr ⟨(x.1,x.2.1),(telAncRoster_mem T P _ hP).mpr ⟨hI,hn,h⟩,by
      obtain ⟨r,k,c⟩:=x
      change c=χ r k at hχ
      simp [hχ]⟩

theorem telAncTriples_order (T:BetaFrequencyTree)(P:FrequencyNode)(χ:ℕ → ℕ → ℂ):
    (telAncTriples T P χ).Pairwise (fun x y=>y.1<x.1):=by
  simpa only [telAncTriples,List.pairwise_map] using telAncRoster_order T P

theorem tel_prefix_contains (xs ys zs:List (ℕ × ℕ × ℂ))(x y:ℕ × ℕ × ℂ)
    (hEq:xs=ys++x::zs)(hOrd:xs.Pairwise (fun p q=>q.1<p.1))
    (hy:y∈xs)(hgt:x.1<y.1):y∈ys:=by
  rw [hEq] at hOrd hy
  rcases List.mem_append.mp hy with hp|hp
  · exact hp
  · rcases List.mem_cons.mp hp with he|he
    · subst y; omega
    · have H:=(List.pairwise_cons.mp (List.pairwise_append.mp hOrd).2.1).1 y he
      omega

theorem tel_prefix_higher (xs ys zs:List (ℕ × ℕ × ℂ))(x y:ℕ × ℕ × ℂ)
    (hEq:xs=ys++x::zs)(hOrd:xs.Pairwise (fun p q=>q.1<p.1))
    (hy:y∈ys):x.1<y.1:=by
  rw [hEq] at hOrd
  exact (List.pairwise_append.mp hOrd).2.2 y hy x (by simp)

def telFullTerms (T:BetaFrequencyTree)(P:FrequencyNode)(F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ):List TreeErrorTerm:=
  fullTreeTerms (telTree T) F χ P.1 P.2 (telAncTriples T P χ)

theorem telFullTerms_data (T:BetaFrequencyTree)(P:FrequencyNode)(hP:T.validNode P)
    (F:ℕ → ℂ)(χ:ℕ → ℕ → ℂ)(e:TreeErrorTerm)(he:e∈telFullTerms T P F χ):
    T.validNode e.node ∧ (T.nodeInterval e.node∩T.nodeInterval P).Nonempty ∧
      e.cutoff=χ e.node.1 e.node.2 ∧
      e.value=(if T.ancestor e.node P then rawTree (telTree T) F e.node.1 e.node.2
        else rawTree (telTree T) F P.1 P.2) ∧
      (∀a∈e.strictAncestors,∃q:ℕ,e.node.1<q∧q≤T.depth∧a=telCut T χ e.node q) ∧
      (∀q:ℕ,e.node.1<q→q≤T.depth→telCut T χ e.node q∈e.strictAncestors):=by
  have hNode:e.node∈telDescRoster T P.1 P.2++telAncRoster T P:=by
    rw [←tel_full_nodes T P F χ]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨hV,hInt⟩:=(tel_fullRoster_mem T P e.node hP).mp hNode
  refine ⟨hV,hInt,?_⟩
  simp only [telFullTerms,fullTreeTerms,List.mem_append,List.mem_map] at he
  rcases he with ⟨e',he',rfl⟩|he
  · have h:=tel_desc_term_data T F χ P.1 P.2 e' he'
    change e'.cutoff=_ ∧ e'.value=_ ∧ _ ∧ _
    rw [if_pos h.1]
    refine ⟨h.2.1,h.2.2.1,?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
        obtain ⟨hV',hn,hA,hχ⟩:=(telAncTriples_mem T P hP χ x).mp hx
        have hlt:P.1<x.1:=by
          by_contra! hh
          have H:=hA.1
          have hEq:P.1=x.1:=by omega
          have hn':P.2=x.2.1:=by simpa [hEq] using hA.2
          exact hn (Prod.ext hEq hn')
        have H:=T.ancestor_trans h.1 hA
        exact ⟨x.1,by change e'.node.1<x.1; have:=h.1.1;omega,hV'.1,hχ.trans (telCut_parent T χ H).symm⟩
      · obtain ⟨q,hq,hq',hEq⟩:=h.2.2.2.1 a ha
        exact ⟨q,hq,hq'.trans hP.1,hEq⟩
    · intro q hq hq'
      by_cases hqP:q≤P.1
      · exact List.mem_append.mpr (Or.inr (h.2.2.2.2 q hq hqP))
      · have hA:=telParentAt_ancestor T P (by omega :P.1≤q)
        let x:ℕ × ℕ × ℂ:=(q,(telParentAt T P q).2,telCut T χ P q)
        have hx:x∈telAncTriples T P χ:=by
          apply (telAncTriples_mem T P hP χ x).mpr
          refine ⟨T.ancestor_valid hP hq' hA,?_,hA,rfl⟩
          intro he
          have H:=congrArg Prod.fst he
          change P.1=q at H
          omega
        apply List.mem_append.mpr
        left
        exact List.mem_map.mpr ⟨x,hx,(telCut_consistent T χ h.1 (by omega :P.1≤q)).symm⟩
  · obtain ⟨ys,zs,x,hEq,hNode',hCut,hRaw,hPath⟩:=tel_anc_term_prefix _ _ _ he
    have hx:x∈telAncTriples T P χ:=by rw [hEq];simp
    obtain ⟨hV',hn,hA,hχ⟩:=(telAncTriples_mem T P hP χ x).mp hx
    have hA':T.ancestor P e.node:=hNode' ▸ hA
    have hn':P≠e.node:=fun h=>hn (h.trans hNode')
    have hNot:¬T.ancestor e.node P:=fun h=>hn' (T.ancestor_antisymm hA' h)
    refine ⟨by simpa [hNode'] using hCut.trans hχ,by rw [if_neg hNot];exact hRaw,?_,?_⟩
    · intro a ha
      rw [hPath] at ha
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp ha
      have hY:y∈telAncTriples T P χ:=by rw [hEq];exact List.mem_append.mpr (Or.inl hy)
      obtain ⟨hv,_,ha,heq⟩:=(telAncTriples_mem T P hP χ y).mp hY
      have hlt:=tel_prefix_higher _ _ _ _ _ hEq (telAncTriples_order T P χ) hy
      have hl:e.node.1<y.1:=by simpa [hNode'] using hlt
      have hh:T.ancestor e.node (y.1,y.2.1):=by
        refine ⟨hl.le,?_⟩
        have H:=hA'.2
        have H2:=ha.2
        change P.2/T.branching^(y.1-P.1)=y.2.1 at H2
        rw [show y.1-P.1=(e.node.1-P.1)+(y.1-e.node.1) by have:=hA'.1;omega,pow_add,←Nat.div_div_eq_div_mul,H] at H2
        exact H2
      exact ⟨y.1,hl,hv.1,heq.trans (telCut_parent T χ hh).symm⟩
    · intro q hq hq'
      have hPP:P.1<q:=by have:=hA'.1;omega
      have hQ:=telParentAt_ancestor T P hPP.le
      let y:ℕ × ℕ × ℂ:=(q,(telParentAt T P q).2,telCut T χ P q)
      have hy:y∈telAncTriples T P χ:=by
        apply (telAncTriples_mem T P hP χ y).mpr
        refine ⟨T.ancestor_valid hP hq' hQ,?_,hQ,rfl⟩
        intro he
        have H:=congrArg Prod.fst he
        change P.1=q at H
        omega
      have hy':y∈ys:=tel_prefix_contains _ _ _ _ _ hEq (telAncTriples_order T P χ) hy (by simpa [hNode'] using hq)
      rw [hPath]
      exact List.mem_map.mpr ⟨y,hy',telCut_consistent T χ hA' hq.le⟩

end
end R532.CFJLZSelection
