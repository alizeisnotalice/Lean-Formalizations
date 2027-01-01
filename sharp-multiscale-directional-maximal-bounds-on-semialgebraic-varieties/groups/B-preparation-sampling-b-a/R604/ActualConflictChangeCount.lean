module
public import R604.ActualConflictAdjacency

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

def startedPairs {α:Type*}[DecidableEq α](A B:Finset α)(r q:α→ℕ):Finset (α×α):=
  adjacentPairs B q\adjacentPairs A r

theorem unchanged_newPair_old_gap {α:Type*}[DecidableEq α]{A B:Finset α}{r q:α→ℕ}
    (hr:Set.InjOn r (A:Set α))(hq:Set.InjOn q (B:Set α)) {a b:α}
    (h:(a,b)∈startedPairs A B r q)
    (ha:a∉changedMarks A B r q)(hb:b∉changedMarks A B r q):
    a∈A∩B∧b∈A∩B∧r a<r b∧(∀c∈A∩B,¬(r a<r c∧r c<r b))∧
      ∃c∈A\B,r a<r c∧r c<r b:=by
  obtain ⟨hNew,hOld⟩:=Finset.mem_sdiff.mp h
  obtain ⟨haB,hbB,hab,hGap⟩:=adjacentPairs_mem.mp hNew
  have haP: a∈A∩B:=by
    apply Finset.mem_inter.mpr
    refine ⟨?_,haB⟩
    by_contra H
    exact ha (by simp [changedMarks,haB,H])
  have hbP:b∈A∩B:=by
    apply Finset.mem_inter.mpr
    refine ⟨?_,hbB⟩
    by_contra H
    exact hb (by simp [changedMarks,hbB,H])
  have hOrder: r a<r b:=(changedMarks_order hr hq haB ha hbP).2.mpr hab
  have hOldGap:∀c∈A∩B,¬(r a<r c∧r c<r b):=by
    intro c hc H
    have h1: q a<q c:=(changedMarks_order hr hq haB ha hc).2.mp H.1
    have h2: q c<q b:=by
      rcases lt_trichotomy (q c) (q b) with hp|hp|hp
      · exact hp
      · have he:=hq (Finset.mem_inter.mp hc).2 hbB hp
        simp [he] at H
      · have hp':=(changedMarks_order hr hq hbB hb hc).2.mpr hp
        omega
    exact hGap c (Finset.mem_inter.mp hc).2 ⟨h1,h2⟩
  refine ⟨haP,hbP,hOrder,hOldGap,?_⟩
  have hMiss:¬∀c∈A,¬(r a<r c∧r c<r b):=by
    intro hh
    exact hOld (adjacentPairs_mem.mpr ⟨(Finset.mem_inter.mp haP).1,(Finset.mem_inter.mp hbP).1,hOrder,hh⟩)
  push_neg at hMiss
  obtain ⟨c,hc,h1,h2⟩:=hMiss
  have hcB:c∉B:=fun h=>hOldGap c (Finset.mem_inter.mpr ⟨hc,h⟩) ⟨h1,h2⟩
  exact ⟨c,Finset.mem_sdiff.mpr ⟨hc,hcB⟩,h1,h2⟩

/-- A deletion is charged at most once to an unchanged-endpoint new
edge; every other new edge has an inserted or inversion-affected
endpoint. This avoids any presumed adjacent-swap algorithm. -/
theorem startedPairs_card {α:Type*}[DecidableEq α]{A B:Finset α}{r q:α→ℕ}
    (hr:Set.InjOn r (A:Set α))(hq:Set.InjOn q (B:Set α)):
    (startedPairs A B r q).card≤(A\B).card+2*(B\A).card+4*(invertedPairs A B r q).card:=by
  classical
  let U:=startedPairs A B r q
  let T:=changedMarks A B r q
  let L:=U.filter (fun p=>p.1∈T)
  let R:=U.filter (fun p=>p.2∈T)
  let Q:=U.filter (fun p=>p.1∉T∧p.2∉T)
  have hUL:L⊆U:=Finset.filter_subset _ _
  have hUR:R⊆U:=Finset.filter_subset _ _
  have hU:U⊆adjacentPairs B q:=Finset.sdiff_subset
  have hL:L.card≤T.card:=by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun p hp=>(Finset.mem_filter.mp hp).2
    · exact fun p hp p' hp' hh=>adjacentPairs_first_inj hq (hU (hUL hp)) (hU (hUL hp')) hh
  have hR:R.card≤T.card:=by
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun p hp=>(Finset.mem_filter.mp hp).2
    · exact fun p hp p' hp' hh=>adjacentPairs_second_inj hq (hU (hUR hp)) (hU (hUR hp')) hh
  have hData:∀p∈Q,p.1∈A∩B∧p.2∈A∩B∧r p.1<r p.2∧
      (∀c∈A∩B,¬(r p.1<r c∧r c<r p.2))∧∃c∈A\B,r p.1<r c∧r c<r p.2:=by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,h1,h2⟩:=Finset.mem_filter.mp hp
    exact unchanged_newPair_old_gap hr hq h h1 h2
  let c:Q→α:=fun p=>Classical.choose (hData p p.property).2.2.2.2
  have hc:∀p:Q,c p∈A\B∧r p.val.1<r (c p)∧r (c p)<r p.val.2:=
    fun p=>Classical.choose_spec (hData p p.property).2.2.2.2
  have hInj:Function.Injective c:=by
    intro p p' he
    have H:=hData p p.property
    have H':=hData p' p'.property
    have K:=hc p
    have K':=hc p'
    have hh:r p.val.1=r p'.val.1:=by
      rcases lt_trichotomy (r p.val.1) (r p'.val.1) with h|h|h
      · exact (H.2.2.2.1 p'.val.1 H'.1 ⟨h,by rw [←he] at K';omega⟩).elim
      · exact h
      · exact (H'.2.2.2.1 p.val.1 H.1 ⟨h,by rw [he] at K;omega⟩).elim
    have hF:p.val.1=p'.val.1:=hr (Finset.mem_inter.mp H.1).1 (Finset.mem_inter.mp H'.1).1 hh
    apply Subtype.ext
    exact adjacentPairs_first_inj hq (hU (Finset.mem_filter.mp p.property).1)
      (hU (Finset.mem_filter.mp p'.property).1) hF
  have hQ:Q.card≤(A\B).card:=by
    have H:Function.Injective (fun p:Q=>(⟨c p,(hc p).1⟩:{a:α // a∈A\B})) :=
      fun p p' h=>hInj (congrArg (fun a:{a:α // a∈A\B}=>a.val) h)
    simpa using Fintype.card_le_of_injective _ H
  have hCover:U⊆L∪R∪Q:=by
    intro p hp
    by_cases h1:p.1∈T
    · simp [L,hp,h1]
    · by_cases h2:p.2∈T
      · simp [R,hp,h2]
      · simp [Q,hp,h1,h2]
  have hC:=Finset.card_le_card hCover
  have h1:=Finset.card_union_le (L∪R) Q
  have h2:=Finset.card_union_le L R
  have hT:=changedMarks_card A B r q
  change T.card≤_ at hT
  change U.card≤_
  omega

end
end R604
