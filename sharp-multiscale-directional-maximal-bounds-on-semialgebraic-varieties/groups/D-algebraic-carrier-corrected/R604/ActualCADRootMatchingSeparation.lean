module
public import R604.ActualCADRootMatchingEquality

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

theorem finite_positive_common_radius (L:Finset ℝ)(h:∀a∈L,0<a):
    ∃ε:ℝ,0<ε∧∀a∈L,2*ε<a:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | @insert a L ha ih=>
    obtain ⟨ε,hε,hL⟩:=ih (fun b hb=>h b (Finset.mem_insert_of_mem hb))
    have ha0:=h a (Finset.mem_insert_self _ _)
    refine ⟨min ε (a/4),lt_min hε (by positivity),?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · have H:=min_le_right ε (b/4)
      linarith
    · have H:=min_le_left ε (a/4)
      linarith [hL b hb]

/-- The same positive radius separates every distinct root in a finite union,
including roots belonging to different input polynomials, and keeps nonreal
roots away from the real axis. -/
theorem finite_complex_root_separation (Z:Finset ℂ):
    ∃ε:ℝ,0<ε∧(∀z∈Z,∀w∈Z,z≠w→2*ε<dist z w)∧
      (∀z∈Z,z.im≠0→2*ε<abs z.im):=by
  let L:Finset ℝ:=((Z.product Z).filter (fun zw=>zw.1≠zw.2)).image
      (fun zw=>dist zw.1 zw.2) ∪
    (Z.filter (fun z=>z.im≠0)).image (fun z=>abs z.im)
  have hL:∀a∈L,0<a:=by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨zw,hw,rfl⟩:=Finset.mem_image.mp h
      exact dist_pos.mpr (Finset.mem_filter.mp hw).2
    · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp h
      exact abs_pos.mpr (Finset.mem_filter.mp hz).2
  obtain ⟨ε,hε,h⟩:=finite_positive_common_radius L hL
  refine ⟨ε,hε,?_,?_⟩
  · intro z hz w hw hzw
    apply h
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨(z,w),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hz,hw⟩,hzw⟩,rfl⟩
  · intro z hz hz0
    apply h
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hz0⟩,rfl⟩

theorem separated_roster_no_new_collision {I J:Type*}(u v:I→ℂ)(a b:J→ℂ)
    (Z:Finset ℂ)(ε:ℝ)
    (hU:∀i,u i∈Z)(hA:∀j,a j∈Z)
    (hSep:∀z∈Z,∀w∈Z,z≠w→2*ε<dist z w)
    (hv:∀i,dist (u i) (v i)<ε)(hb:∀j,dist (a j) (b j)<ε)
    (i:I)(j:J)(h:v i=b j):u i=a j:=by
  by_contra H
  have hS:=hSep _ (hU i) _ (hA j) H
  have ht:=dist_triangle (u i) (v i) (a j)
  rw [h,dist_comm (b j) (a j)] at ht
  have hv':dist (u i) (b j)<ε:=by simpa only [←h] using hv i
  linarith [hb j]

theorem separated_roster_cross_equality {I J:Type*}[Fintype I][Fintype J]
    (u v:I→ℂ)(a b:J→ℂ)(Z:Finset ℂ)(ε:ℝ)
    (hU:∀i,u i∈Z)(hA:∀j,a j∈Z)
    (hSep:∀z∈Z,∀w∈Z,z≠w→2*ε<dist z w)
    (hv:∀i,dist (u i) (v i)<ε)(hb:∀j,dist (a j) (b j)<ε)
    (hu:(rosterMultiset u).toFinset.card=(rosterMultiset v).toFinset.card)
    (ha:(rosterMultiset a).toFinset.card=(rosterMultiset b).toFinset.card)
    (hC:(rosterMultiset u∩rosterMultiset a).card=(rosterMultiset v∩rosterMultiset b).card):
    (∀i i',u i=u i'↔v i=v i')∧(∀j j',a j=a j'↔b j=b j')∧
      (∀i j,u i=a j↔v i=b j):=by
  obtain ⟨f,hf,hg⟩:=exists_common_reverse_roster_map u v a b
    (separated_roster_no_new_collision u v u v Z ε hU hU hSep hv hv)
    (separated_roster_no_new_collision a b a b Z ε hA hA hSep hb hb)
    (separated_roster_no_new_collision u v a b Z ε hU hA hSep hv hb)
  exact ⟨matched_roster_equality u v f hf hu,matched_roster_equality a b f hg ha,
    matched_roster_cross_equality u v a b f hf hg hu ha hC⟩

end
end R604
