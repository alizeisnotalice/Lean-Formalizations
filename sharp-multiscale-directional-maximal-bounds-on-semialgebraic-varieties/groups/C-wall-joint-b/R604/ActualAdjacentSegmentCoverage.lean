module
public import R604.ActualConflictFreshCount

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section

theorem actual_adjacent_gap_height {α:Type*}[DecidableEq α]
    (A:Finset α)(r:α→ℕ)(h:α→ℝ)(t:ℝ)
    (hMono:∀a∈A,∀b∈A,r a≤r b→h a≤h b)
    (hBelow:∃a∈A,h a<t)(hAbove:∃b∈A,t<h b)(hAvoid:∀a∈A,h a≠t):
    ∃a b:α,(a,b)∈adjacentPairs A r∧h a<t∧t<h b∧
      (∀u∈A,h u<t→h u≤h a)∧(∀u∈A,t<h u→h b≤h u):=by
  let A₁:=A.filter (fun a=>h a<t)
  let A₂:=A.filter (fun a=>t<h a)
  have h1:A₁.Nonempty:=by
    obtain ⟨a,ha,ht⟩:=hBelow
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩⟩
  have h2:A₂.Nonempty:=by
    obtain ⟨a,ha,ht⟩:=hAbove
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩⟩
  obtain ⟨a,ha,hMax⟩:=Finset.exists_max_image A₁ r h1
  obtain ⟨b,hb,hMin⟩:=Finset.exists_min_image A₂ r h2
  obtain ⟨haA,haT⟩:=Finset.mem_filter.mp ha
  obtain ⟨hbA,hbT⟩:=Finset.mem_filter.mp hb
  have hR:r a<r b:=lt_of_not_ge (fun hR=>not_lt_of_ge (hMono b hbA a haA hR) (haT.trans hbT))
  refine ⟨a,b,adjacentPairs_mem.mpr ⟨haA,hbA,hR,?_⟩,haT,hbT,?_,?_⟩
  · intro u hu hMid
    rcases lt_or_gt_of_ne (hAvoid u hu) with huT|huT
    · exact (not_lt_of_ge (hMax u (Finset.mem_filter.mpr ⟨hu,huT⟩))) hMid.1
    · exact (not_lt_of_ge (hMin u (Finset.mem_filter.mpr ⟨hu,huT⟩))) hMid.2
  · intro u hu ht
    exact hMono u hu a haA (hMax u (Finset.mem_filter.mpr ⟨hu,ht⟩))
  · intro u hu ht
    exact hMono b hbA u hu (hMin u (Finset.mem_filter.mpr ⟨hu,ht⟩))

/-- Every actual adjacent edge in a column belongs to a maximal
consecutive string, not just a singleton or an assumed partition. -/
theorem actual_adjacent_segment_cover {α:Type*}[DecidableEq α]
    {L j:ℕ}(A:ℕ→Finset α)(r:ℕ→α→ℕ)(p:α×α)
    (hj:j≤L)(hp:p∈adjacentPairs (A j) (r j)):
    ∃S:AdjacentSegment α,IsAdjacentSegment L A r S∧S.edge=p∧S.l≤j∧j≤S.u:=by
  let I:Finset ℕ:=(Finset.range (j+1)).filter (fun l=>∀k∈Finset.Icc l j,p∈adjacentPairs (A k) (r k))
  let J:Finset ℕ:=(Finset.Icc j L).filter (fun u=>∀k∈Finset.Icc j u,p∈adjacentPairs (A k) (r k))
  have hJJ:∀k∈Finset.Icc j j,p∈adjacentPairs (A k) (r k):=by
    intro k hk
    have he:k=j:=le_antisymm (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
    subst k
    exact hp
  have hI:I.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hJJ⟩⟩
  have hJ:J.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hj⟩,hJJ⟩⟩
  let l:=I.min' hI
  let u:=J.max' hJ
  have hl:=Finset.mem_filter.mp (I.min'_mem hI)
  have hu:=Finset.mem_filter.mp (J.max'_mem hJ)
  have hlJ:l≤j:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hl.1)
  have huJ:=Finset.mem_Icc.mp hu.1
  refine ⟨⟨l,u,p⟩,⟨hlJ.trans huJ.1,huJ.2,?_,?_,?_⟩,rfl,hlJ,huJ.1⟩
  · intro k hk
    have hK:=Finset.mem_Icc.mp hk
    rcases le_total k j with h|h
    · exact hl.2 k (Finset.mem_Icc.mpr ⟨hK.1,h⟩)
    · exact hu.2 k (Finset.mem_Icc.mpr ⟨h,hK.2⟩)
  · intro hL hPrev
    change 0<l at hL
    change p∈adjacentPairs (A (l-1)) (r (l-1)) at hPrev
    have H:l-1∈I:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    · exact (not_lt_of_ge (I.min'_le _ H)) (by omega)
    · intro k hk
      have hK:=Finset.mem_Icc.mp hk
      by_cases h:k=l-1
      · simpa [h] using hPrev
      · exact hl.2 k (Finset.mem_Icc.mpr ⟨by omega,hK.2⟩)
  · intro hU hNext
    change u<L at hU
    change p∈adjacentPairs (A (u+1)) (r (u+1)) at hNext
    have H:u+1∈J:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    · exact (not_lt_of_ge (J.le_max' _ H)) (by omega)
    · intro k hk
      have hK:=Finset.mem_Icc.mp hk
      by_cases h:k=u+1
      · simpa [h] using hNext
      · exact hu.2 k (Finset.mem_Icc.mpr ⟨hK.1,by omega⟩)

theorem actual_adjacent_segment_unique {α:Type*}[DecidableEq α]{L j:ℕ}{A:ℕ→Finset α}{r:ℕ→α→ℕ}
    {S T:AdjacentSegment α}(hS:IsAdjacentSegment L A r S)(hT:IsAdjacentSegment L A r T)
    (hE:S.edge=T.edge)(hSJ:S.l≤j∧j≤S.u)(hTJ:T.l≤j∧j≤T.u):S=T:=by
  have hL:S.l=T.l:=by
    rcases lt_trichotomy S.l T.l with h|h|h
    · have hP:=hS.2.2.1 (T.l-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [hE] at hP
      exact (hT.2.2.2.1 (by omega) hP).elim
    · exact h
    · have hP:=hT.2.2.1 (S.l-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      rw [←hE] at hP
      exact (hS.2.2.2.1 (by omega) hP).elim
  exact segment_start_inj hS hT hL hE

end
end R604
