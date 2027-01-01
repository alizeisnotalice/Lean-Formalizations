module
public import R604.ActualPhysicalSampleGap

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem physical_mark_key_lt_of_height_lt {α:Type*}(k:α→ConflictPriorityKey){a b:α}
    (h:(ofLex (k a)).1<(ofLex (k b)).1):k a<k b:=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem full_mark_present_split {β Ω κ:Type*}[Fintype β][DecidableEq β]{r B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(j:ℕ)
    (p:MarkName (β⊕Fin r) B)
    (hp:p∈D.samplePresent Finset.univ (fun i=>fullMarkSample x y i.val) j):
    (∃a∈D.samplePresent Finset.univ (fun i=>x i.val) j,p=oldMarkLift (r:=r) a)∨
      p∈allFreshMarks β r B:=by
  rcases p with a|⟨i,m⟩
  · exact Or.inl ⟨.inl a,by simp [FiniteMarkFamily.samplePresent],rfl⟩
  · cases i with
    | inl i=>
      exact Or.inl ⟨.inr (i,m),(D.old_lift_present x y j (.inr (i,m))).mp hp,rfl⟩
    | inr i=>
      exact Or.inr (Finset.mem_image.mpr ⟨(i,m),Finset.mem_univ _,rfl⟩)

/-- The actual fresh clipped arrangement inside the maximal old segment
contains the new label gap. Its chosen adjacent endpoints are nearest
among all full sample marks, not just among the clipped subset. The
true number of possible new strings is exactly newSegmentCount. -/
theorem actual_physical_clipped_gap_segment {β Ω:Type*}[Fintype β][DecidableEq β]
    {r B L:ℕ}(D:FiniteMarkFamily Ω ConflictPriorityKey B)(x:β→Ω)(y:Fin r→Ω)
    (C:MarkSegmentName β L B)(hC:C∈D.segmentFamily Finset.univ (fun i=>x i.val))
    (j:ℕ)(hj₁:C.1.val≤j)(hj₂:j≤C.2.1.val)
    (t:ℝ)
    (ht₁:(ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j C.2.2.1)).1<t)
    (ht₂:t<(ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j C.2.2.2)).1)
    (hOld:∀a∈D.samplePresent Finset.univ (fun i=>x i.val) j,
      (ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j a)).1≤(ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j C.2.2.1)).1∨
      (ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j C.2.2.2)).1≤(ofLex (D.sampleKey Finset.univ (fun i=>x i.val) j a)).1)
    (hAvoid:∀a∈D.samplePresent Finset.univ (fun i=>fullMarkSample x y i.val) j,
      (ofLex (D.sampleKey Finset.univ (fun i=>fullMarkSample x y i.val) j a)).1≠t):
    let A:=D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j
    let h:=fun a=>(ofLex (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j a)).1
    ∃S∈D.newSegmentRoster x y C,
      S.l≤j-C.1.val∧j-C.1.val≤S.u∧
      S.edge.1∈A∧S.edge.2∈A∧h S.edge.1<t∧t<h S.edge.2∧
      (∀a∈A,h a<t→h a≤h S.edge.1)∧(∀a∈A,t<h a→h S.edge.2≤h a):=by
  dsimp only
  let A₀:=fun k=>D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) k
  let k₀:=fun k=>D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) k
  let A:=fun k=>A₀ (C.1.val+k)
  let k:=fun q=>k₀ (C.1.val+q)
  let q:=fun l=>markRank (k l)
  let a:=oldMarkLift (r:=r) C.2.2.1
  let b:=oldMarkLift (r:=r) C.2.2.2
  let V:=fun l=>clippedMarks (A l) (q l) (allFreshMarks β r B) a b
  let i:=j-C.1.val
  let h:=fun u=>(ofLex (k₀ j u)).1
  have hi:C.1.val+i=j:=by omega
  have hiL:i≤C.2.1.val-C.1.val:=by omega
  have hOldEdge: (C.2.2.1,C.2.2.2)∈adjacentPairs
    (D.samplePresent Finset.univ (fun i=>x i.val) j) (markRank (D.sampleKey Finset.univ (fun i=>x i.val) j)):=
    (Finset.mem_filter.mp hC).2.2.2.1 j (Finset.mem_Icc.mpr ⟨hj₁,hj₂⟩)
  have ha:a∈A i:=by
    change a∈A₀ (C.1.val+i)
    rw [hi]
    exact (D.old_lift_present x y j _).mpr (adjacentPairs_mem.mp hOldEdge).1
  have hb:b∈A i:=by
    change b∈A₀ (C.1.val+i)
    rw [hi]
    exact (D.old_lift_present x y j _).mpr (adjacentPairs_mem.mp hOldEdge).2.1
  have hVa:a∈V i:=by simp [V,clippedMarks]
  have hVb:b∈V i:=by simp [V,clippedMarks]
  have hSub:V i⊆A₀ j:=by
    have H:=clippedMarks_subset (r:=q i) (F:=allFreshMarks β r B) ha hb
    change V i⊆A₀ (C.1.val+i) at H
    rwa [hi] at H
  have haT:h a<t:=by
    unfold h k₀ a
    rw [D.old_lift_key]
    exact ht₁
  have hbT:t<h b:=by
    unfold h k₀ b
    rw [D.old_lift_key]
    exact ht₂
  have hm:∀u∈V i,∀v∈V i,q i u≤q i v→h u≤h v:=by
    intro u hu v hv huv
    unfold q k at huv
    rw [hi] at huv
    exact priority_mark_rank_height_mono _ huv
  obtain ⟨u,v,hUV,huT,hvT,hMax,hMin⟩:=actual_adjacent_gap_height (V i) (q i) h t hm
    ⟨a,hVa,haT⟩ ⟨b,hVb,hbT⟩ (fun u hu=>hAvoid u (hSub hu))
  obtain ⟨S,hS,hSE,hSi,hSi'⟩:=actual_adjacent_segment_cover V q (u,v) hiL hUV
  have hRoster:S∈D.newSegmentRoster x y C:=
    (adjacentSegmentRoster_mem (fun _ _=>Finset.subset_univ _) S).mpr hS
  have huV:u∈V i:=(adjacentPairs_mem.mp hUV).1
  have hvV:v∈V i:=(adjacentPairs_mem.mp hUV).2.1
  have hInterior:∀w∈A₀ j,h a<h w→h w<h b→w∈V i:=by
    intro w hw hAw hWb
    rcases full_mark_present_split D x y j w hw with ⟨p,hp,rfl⟩|hFresh
    · have H:=hOld p hp
      unfold h k₀ a at hAw
      unfold h k₀ b at hWb
      rw [D.old_lift_key,D.old_lift_key] at hAw hWb
      exact (H.elim (fun hh=>not_lt_of_ge hh hAw) (fun hh=>not_lt_of_ge hh hWb)).elim
    · have hR₁:markRank (k₀ j) a<markRank (k₀ j) w:=markRank_of_key_lt _ (physical_mark_key_lt_of_height_lt _ hAw)
      have hR₂:markRank (k₀ j) w<markRank (k₀ j) b:=markRank_of_key_lt _ (physical_mark_key_lt_of_height_lt _ hWb)
      unfold V clippedMarks
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_inter.mpr ⟨?_,hFresh⟩,?_,?_⟩
      · change w∈A₀ (C.1.val+i);rwa [hi]
      · unfold q k;rw [hi];exact hR₁
      · unfold q k;rw [hi];exact hR₂
  have hMaxAll:∀w∈A₀ j,h w<t→h w≤h u:=by
    intro w hw ht
    by_cases H:h w≤h a
    · exact H.trans (hMax a hVa haT)
    · exact hMax w (hInterior w hw (lt_of_not_ge H) (ht.trans hbT)) ht
  have hMinAll:∀w∈A₀ j,t<h w→h v≤h w:=by
    intro w hw ht
    by_cases H:h b≤h w
    · exact (hMin b hVb hbT).trans H
    · exact hMin w (hInterior w hw (haT.trans ht) (lt_of_not_ge H)) ht
  refine ⟨S,hRoster,hSi,hSi',?_,?_,?_,?_,?_,?_⟩ <;> rw [hSE]
  · exact hSub huV
  · exact hSub hvV
  · exact huT
  · exact hvT
  · exact hMaxAll
  · exact hMinAll

end
end R604
