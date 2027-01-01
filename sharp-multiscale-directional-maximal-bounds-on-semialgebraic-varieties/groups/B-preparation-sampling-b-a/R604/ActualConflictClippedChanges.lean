module
public import R604.ActualConflictMarkMoment

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def clippedMarks {α:Type*}[DecidableEq α](A:Finset α)(r:α→ℕ)(F:Finset α)(a b:α):Finset α:=
  insert a (insert b ((A∩F).filter (fun c=>r a<r c∧r c<r b)))

theorem clippedMarks_subset {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}{F:Finset α}{a b:α}
    (ha:a∈A)(hb:b∈A):clippedMarks A r F a b⊆A:=by
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl|hc
  · exact ha
  rcases Finset.mem_insert.mp hc with rfl|hc
  · exact hb
  · exact (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).1

theorem clippedMarks_mem_regular {α:Type*}[DecidableEq α]{A:Finset α}{r:α→ℕ}{F:Finset α}{a b c:α}
    (ha:c≠a)(hb:c≠b):c∈clippedMarks A r F a b↔c∈A∧c∈F∧r a<r c∧r c<r b:=by
  simp [clippedMarks,ha,hb,and_assoc]

theorem clippedMarks_deletion {α:Type*}[DecidableEq α]{A A':Finset α}{r q:α→ℕ}{F:Finset α}{a b c:α}
    (ha:a∈A∩A')(hb:b∈A∩A') (hq:Set.InjOn q (A':Set α))
    (h:c∈clippedMarks A r F a b\clippedMarks A' q F a b):
    c∈A\A'∨(a,c)∈invertedPairs A A' r q∨(c,b)∈invertedPairs A A' r q:=by
  obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp h
  have hca:c≠a:=by rintro rfl;exact h2 (by simp [clippedMarks])
  have hcb:c≠b:=by rintro rfl;exact h2 (by simp [clippedMarks])
  obtain ⟨hc,hF,hL,hU⟩:=(clippedMarks_mem_regular hca hcb).mp h1
  by_cases hc':c∈A'
  · have hP:c∈A∩A':=Finset.mem_inter.mpr ⟨hc,hc'⟩
    by_cases hqL:q a<q c
    · have hqU:¬q c<q b:=fun H=>h2 ((clippedMarks_mem_regular hca hcb).mpr ⟨hc',hF,hqL,H⟩)
      have hRev:q b<q c:=lt_of_le_of_ne (le_of_not_gt hqU)
        (fun hEq=>hcb (hq hc' (Finset.mem_inter.mp hb).2 hEq.symm))
      exact Or.inr (Or.inr (by simp [invertedPairs,hP,hb,hU,hRev]))
    · have hRev:q c<q a:=lt_of_le_of_ne (le_of_not_gt hqL)
        (fun hEq=>hca (hq hc' (Finset.mem_inter.mp ha).2 hEq))
      exact Or.inr (Or.inl (by simp [invertedPairs,ha,hP,hL,hRev]))
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hc,hc'⟩)

theorem clippedMarks_insertion {α:Type*}[DecidableEq α]{A A':Finset α}{r q:α→ℕ}{F:Finset α}{a b c:α}
    (ha:a∈A∩A')(hb:b∈A∩A') (hr:Set.InjOn r (A:Set α))
    (h:c∈clippedMarks A' q F a b\clippedMarks A r F a b):
    c∈A'\A∨(c,a)∈invertedPairs A A' r q∨(b,c)∈invertedPairs A A' r q:=by
  have H:=clippedMarks_deletion (r:=q) (q:=r)
    (by simpa [Finset.inter_comm] using ha) (by simpa [Finset.inter_comm] using hb) hr h
  rcases H with H|H|H
  · exact Or.inl H
  · exact Or.inr (Or.inl (by simpa [invertedPairs,Finset.inter_comm,and_comm,and_left_comm] using H))
  · exact Or.inr (Or.inr (by simpa [invertedPairs,Finset.inter_comm,and_comm,and_left_comm] using H))

theorem clippedMarks_inverted_subset {α:Type*}[DecidableEq α]{A A':Finset α}{r q:α→ℕ}{F:Finset α}{a b:α}
    (ha:a∈A∩A')(hb:b∈A∩A'):
    invertedPairs (clippedMarks A r F a b) (clippedMarks A' q F a b) r q⊆invertedPairs A A' r q:=by
  rintro ⟨u,v⟩ h
  obtain ⟨hA,h1,h2⟩:=Finset.mem_filter.mp h
  obtain ⟨hu,hv⟩:=Finset.mem_product.mp hA
  have hAs:=clippedMarks_subset (r:=r) (F:=F) (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
  have hA's:=clippedMarks_subset (r:=q) (F:=F) (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_inter.mpr ⟨hAs (Finset.mem_inter.mp hu).1,hA's (Finset.mem_inter.mp hu).2⟩,
      Finset.mem_inter.mpr ⟨hAs (Finset.mem_inter.mp hv).1,hA's (Finset.mem_inter.mp hv).2⟩⟩,h1,h2⟩

end
end R604
