module
public import R604.ActualCADRootLocalMatching

@[expose] public section
namespace R604
open Polynomial Set
open scoped Classical
noncomputable section

def rosterMultiset {I α:Type*}[Fintype I](u:I→α):Multiset α:=
  Multiset.map u Finset.univ.val

theorem rosterMultiset_toFinset {I α:Type*}[Fintype I][DecidableEq α](u:I→α):
    (rosterMultiset u).toFinset=Finset.univ.image u:=by
  ext z
  simp [rosterMultiset,Multiset.mem_map]

theorem rosterMultiset_mem {I α:Type*}[Fintype I](u:I→α)(z:α):
    z∈rosterMultiset u↔∃i,u i=z:=by
  simp [rosterMultiset,Multiset.mem_map]

theorem rosterMultiset_map {I α β:Type*}[Fintype I](u:I→α)(f:α→β):
    (rosterMultiset u).map f=rosterMultiset (f∘u):=by
  simp [rosterMultiset,Multiset.map_map]

theorem matched_roster_equality {I:Type*}[Fintype I]
    (u v:I→ℂ)(f:ℂ→ℂ)(hf:∀i,f (v i)=u i)
    (hc:(rosterMultiset u).toFinset.card=(rosterMultiset v).toFinset.card):
    ∀i j,u i=u j↔v i=v j:=by
  have hi : Set.InjOn f (Finset.univ.image v:Finset ℂ):=by
    apply Finset.injOn_of_card_image_eq
    rw [Finset.image_image,show f∘v=u by funext i;exact hf i]
    simpa only [rosterMultiset_toFinset] using hc
  intro i j
  constructor
  · intro H
    exact hi (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (by rw [hf i,hf j,H])
  · intro H
    rw [←hf i,←hf j,H]

/-- A common reverse matching across two rosters, combined with preserved
distinct counts and total intersection multiplicity, preserves all equality
patterns, not merely root counts. -/
theorem matched_roster_cross_equality {I J:Type*}[Fintype I][Fintype J]
    (u v:I→ℂ)(a b:J→ℂ)(f:ℂ→ℂ)(hf:∀i,f (v i)=u i)
    (hg:∀j,f (b j)=a j)
    (hu:(rosterMultiset u).toFinset.card=(rosterMultiset v).toFinset.card)
    (ha:(rosterMultiset a).toFinset.card=(rosterMultiset b).toFinset.card)
    (hC:(rosterMultiset u∩rosterMultiset a).card=(rosterMultiset v∩rosterMultiset b).card):
    ∀i j,u i=a j↔v i=b j:=by
  have hmap : (rosterMultiset v∩rosterMultiset b).map f =
      rosterMultiset u∩rosterMultiset a:=by
    apply Multiset.eq_of_le_of_card_le
    · apply le_inf
      · have H:=Multiset.map_le_map (f:=f) (inf_le_left:rosterMultiset v∩rosterMultiset b≤rosterMultiset v)
        rw [rosterMultiset_map,show f∘v=u by funext i;exact hf i] at H
        exact H
      · have H:=Multiset.map_le_map (f:=f) (inf_le_right:rosterMultiset v∩rosterMultiset b≤rosterMultiset b)
        rw [rosterMultiset_map,show f∘b=a by funext j;exact hg j] at H
        exact H
    · rw [Multiset.card_map,hC]
  intro i j
  constructor
  · intro hij
    have hmem:u i∈rosterMultiset u∩rosterMultiset a:=by
      rw [Multiset.mem_inter]
      exact ⟨(rosterMultiset_mem u _).mpr ⟨i,rfl⟩,
        (rosterMultiset_mem a _).mpr ⟨j,hij.symm⟩⟩
    rw [←hmap,Multiset.mem_map] at hmem
    obtain ⟨z,hz,hfz⟩:=hmem
    rw [Multiset.mem_inter,rosterMultiset_mem,rosterMultiset_mem] at hz
    obtain ⟨⟨i',hi'⟩,⟨j',hj'⟩⟩:=hz
    have H1:u i'=u i:=by rw [←hf i',hi',hfz]
    have H2:a j'=a j:=by rw [←hg j',hj',hfz,hij]
    have hvi:= (matched_roster_equality u v f hf hu i' i).mp H1
    have hvj:= (matched_roster_equality a b f hg ha j' j).mp H2
    rw [←hvi,←hvj,hi',hj']
  · intro H
    rw [←hf i,←hg j,H]

/-- The reverse map on the two actual root rosters is constructible from
noncollision, without arbitrary consistency assumptions. -/
theorem exists_common_reverse_roster_map {I J:Type*}(u v:I→ℂ)(a b:J→ℂ)
    (hv:∀i i',v i=v i'→u i=u i')
    (hb:∀j j',b j=b j'→a j=a j')
    (hc:∀i j,v i=b j→u i=a j):
    ∃f:ℂ→ℂ,(∀i,f (v i)=u i)∧(∀j,f (b j)=a j):=by
  let f:ℂ→ℂ:=fun z=>
    if h:∃i,v i=z then u h.choose else
    if h:∃j,b j=z then a h.choose else 0
  refine ⟨f,?_,?_⟩
  · intro i
    have H:∃i',v i'=v i:=⟨i,rfl⟩
    unfold f
    rw [dif_pos H]
    exact hv _ _ H.choose_spec
  · intro j
    unfold f
    split_ifs with H H'
    · exact hc _ j H.choose_spec
    · exact hb _ _ H'.choose_spec
    · exact False.elim (H' ⟨j,rfl⟩)

end
end R604
