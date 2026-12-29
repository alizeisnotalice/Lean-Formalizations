module
public import R532.ActualRWBranchGaps

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranch_finite_disjoint_approx {ι:Type*} {A:Set ι}
    (hCount:A.Countable) (G:ι→Set ℝ) (hG:∀p∈A,MeasurableSet (G p))
    (hDisj:A.PairwiseDisjoint G) (hFin:volume (⋃p∈A,G p)≠⊤)
    {e:ℝ≥0∞}(he:0 < e) :
    ∃ F:Finset ι,(∀p∈F,p∈A) ∧ volume ((⋃p∈A,G p)\⋃p∈F,G p) < e:=by
  let μ:Measure ℝ:=volume
  have hFinSum:=hFin
  rw [measure_biUnion hCount hDisj hG] at hFinSum
  have hS:Summable (fun p:A=>μ (G p.val)):=CompleteLattice.summable
  have hTail:Tendsto (fun F:Finset A=>∑p∈F,μ (G p.val)) atTop (𝓝 (∑'p:A,μ (G p.val))):=hS.hasSum
  have hT:Tendsto (fun F:Finset A=>(∑'p:A,μ (G p.val))-∑p∈F,μ (G p.val)) atTop (𝓝 0):=by
    have H:=(ENNReal.continuous_sub_left hFinSum).continuousAt.tendsto.comp hTail
    rw [tsub_self] at H
    convert H using 1
    funext F
    simp only [Function.comp_apply,μ]
  obtain ⟨F,hF⟩:=(hT.eventually (gt_mem_nhds he)).exists
  let F':Finset ι:=F.image Subtype.val
  refine ⟨F',?_,?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q,hq,rfl⟩
    exact q.property
  have hEq:(⋃p∈F',G p)=(⋃p∈F,G p.val):=by
    ext x
    simp only [Set.mem_iUnion,F',Finset.mem_image]
    constructor
    · rintro ⟨p,⟨q,hq,rfl⟩,hx⟩
      exact ⟨q,hq,hx⟩
    · rintro ⟨p,hp,hx⟩
      exact ⟨p.val,⟨p,hp,rfl⟩,hx⟩
  have hSub:(⋃p∈F,G p.val)⊆⋃p∈A,G p:=by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
    exact Set.mem_iUnion₂.mpr ⟨p.val,p.property,hxp⟩
  have hFm:MeasurableSet (⋃p∈F,G p.val):=
    F.finite_toSet.measurableSet_biUnion (fun p _=>hG p.val p.property)
  have hFsum:μ (⋃p∈F,G p.val)=∑p∈F,μ (G p.val):=
    measure_biUnion_finset (fun p hp q hq hn=>hDisj p.property q.property (fun h=>hn (Subtype.ext h)))
      (fun p _=>hG p.val p.property)
  change μ ((⋃p∈A,G p)\⋃p∈F',G p) < e
  rw [hEq,measure_sdiff hSub hFm.nullMeasurableSet (ne_top_of_le_ne_top hFin (measure_mono hSub)),
    measure_biUnion hCount hDisj hG,hFsum]
  exact hF

/-- A genuine finite disjoint Vitali subfamily of acceptable closed scale
intervals, not an assumption of a finite scale cover. -/
theorem rwBranch_vitali_finite (S:Set ℝ) (Good:ℝ×ℝ→Prop)
    (hFine:∀ x∈S,∀ ε:ℝ,0 < ε → ∃ r:ℝ,0 < r ∧ r ≤ ε ∧
      Good (x-r,x+r))
    (hGood:∀p,Good p→Icc p.1 p.2⊆Icc 0 1)
    {e:ℝ≥0∞}(he:0 < e) :
    ∃ F:Finset (ℝ×ℝ),
      (∀p∈F,p.1 < p.2∧Good p)∧
      (↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Icc p.1 p.2)∧
      volume (S\⋃p∈F,Icc p.1 p.2) < e:=by
  let v:=IsUnifLocDoublingMeasure.vitaliFamily (volume:Measure ℝ) 1
  let A:ℝ→Set (Set ℝ):=fun x=>{B | ∃r:ℝ,0 < r ∧ Good (x-r,x+r)∧B=closedBall x r}
  have hFine':v.FineSubfamilyOn A S:=by
    intro x hx ε hε
    obtain ⟨r,hr,hre,hR⟩:=hFine x hx ε hε
    refine ⟨closedBall x r,⟨?_,⟨r,hr,hR,rfl⟩⟩,closedBall_subset_closedBall hre⟩
    exact IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul volume (K:=1)
      (by simpa using hr.le) hr
  let K := hFine'.index
  let G := hFine'.covering
  have hCount:K.Countable:=hFine'.index_countable
  have hG:∀p∈K,MeasurableSet (G p):=fun _ hp=>hFine'.measurableSet_u hp
  have hDisj:K.PairwiseDisjoint G:=hFine'.covering_disjoint
  have hS:volume (S\⋃p∈K,G p)=0:=hFine'.measure_sdiff_biUnion
  have hSub:∀ p∈K,G p⊆Icc (0:ℝ) 1:=by
    intro p hp
    obtain ⟨r,hr,hR,heq⟩:=hFine'.covering_mem hp
    change hFine'.covering p⊆Icc 0 1
    rw [heq,Real.closedBall_eq_Icc]
    exact hGood _ hR
  have hFin:volume (⋃p∈K,G p)≠⊤:=ne_top_of_le_ne_top (by simp : volume (Icc (0:ℝ) 1)≠⊤)
    (measure_mono (fun x hx=>by
      rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
      exact hSub p hp hxp))
  obtain ⟨F,hF,hTail⟩:=rwBranch_finite_disjoint_approx hCount G hG hDisj hFin he
  have hChoice:∀p:{p // p∈F},∃ r:ℝ,0 < r ∧ Good (p.val.1-r,p.val.1+r)∧G p.val=Icc (p.val.1-r) (p.val.1+r):=by
    intro p
    obtain ⟨r,hr,hR,heq⟩:=hFine'.covering_mem (hF p.val p.property)
    refine ⟨r,hr,hR,?_⟩
    change hFine'.covering p.val=Icc _ _
    rw [heq,Real.closedBall_eq_Icc]
  choose r hr hR hEq using hChoice
  let Q:{p // p∈F}→ℝ×ℝ:=fun p=>(p.val.1-r p,p.val.1+r p)
  let F':Finset (ℝ×ℝ):=F.attach.image Q
  refine ⟨F',?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨by dsimp[Q];linarith [hr q],hR q⟩
  · intro p hp q hq hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
    have hne:a.val≠b.val:=fun h=>hn (congrArg Q (Subtype.ext h))
    have H:=hDisj (hF a.val a.property) (hF b.val b.property) hne
    change Disjoint (G a.val) (G b.val) at H
    rw [hEq a,hEq b] at H
    exact H
  have hUnion:(⋃p∈F',Icc p.1 p.2)=(⋃p∈F,G p):=by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact Set.mem_iUnion₂.mpr ⟨q.val,q.property,by rw [hEq q];exact hxp⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p,hp,hxp⟩
      let q:{p // p∈F}:=⟨p,hp⟩
      exact Set.mem_iUnion₂.mpr ⟨Q q,Finset.mem_image.mpr ⟨q,Finset.mem_attach _ _,rfl⟩,by
        change x∈Icc (p.1-r q) (p.1+r q)
        have hh:G q.val=Icc (p.1-r q) (p.1+r q):=hEq q
        change x∈G q.val at hxp
        rwa [hh] at hxp⟩
  rw [hUnion]
  calc
    _ ≤ volume ((S\⋃p∈K,G p) ∪ ((⋃p∈K,G p)\⋃p∈F,G p)):=measure_mono (by
      intro x hx
      by_cases h:x∈⋃p∈K,G p
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩)
    _ ≤ volume (S\⋃p∈K,G p)+volume ((⋃p∈K,G p)\⋃p∈F,G p):=measure_union_le _ _
    _ < e:=by rw [hS,zero_add];exact hTail

end
end R532
