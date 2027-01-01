module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualGapSkeletonDisjoint
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set

theorem allCornerSigns_nodup (m:ℕ):(allCornerSigns m).Nodup:=by
  induction m with
  | zero=>simp [allCornerSigns]
  | succ m ih=>
    rw [allCornerSigns,List.nodup_append']
    exact ⟨ih.map (fun a b h=>List.cons.inj h |>.2),ih.map (fun a b h=>List.cons.inj h |>.2),by
      intro a ha hb
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
      obtain ⟨w,hw,he⟩:=List.mem_map.mp hb
      simp at he⟩

-- Exact definition is in OriginalScopeWordVocabulary.

theorem paperSignBlock_mem {n:ℕ}(i:Fin n)(m:ℕ){w:List (Fin n×Bool)}:
    w∈paperSignBlock i m↔w.length=m∧∀a∈w,a.1=i:=by
  classical
  constructor
  · intro hw
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw)
    exact ⟨by rw [List.length_map];exact (allCornerSigns_mem _ _).mp hv,by
      intro a ha;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha;rfl⟩
  · rintro ⟨hlen,hlabel⟩
    let v:=w.map (fun a=>!a.2)
    have hv:v∈allCornerSigns m:=(allCornerSigns_mem _ _).mpr (by simpa [v] using hlen)
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨v,hv,?_⟩
    unfold v
    rw [List.map_map]
    conv_rhs => rw [←List.map_id w]
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_apply,Bool.not_not]
    exact Prod.ext (hlabel a ha).symm rfl

-- Exact definition is in OriginalScopeWordVocabulary.

theorem paperPrefixBlocks_succ {n:ℕ}(m:Fin n→ℕ){l:ℕ}(hl:l<n):
    paperPrefixBlocks m (l+1)=(paperPrefixBlocks m l).biUnion
      (fun w=>(paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩)).image (fun v=>w++v)):=by
  rw [paperPrefixBlocks,dif_pos hl]

theorem paperPrefixBlocks_label {n:ℕ}(m:Fin n→ℕ){l:ℕ}{w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m l):
    ∀a∈w,a.1.val<l:=by
  induction l generalizing w with
  | zero=>simp [paperPrefixBlocks] at hw;subst w;simp
  | succ l ih=>
    by_cases hl:l<n
    · rw [paperPrefixBlocks_succ m hl] at hw
      obtain ⟨u,hu,h⟩:=Finset.mem_biUnion.mp hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact (ih hu a ha).trans (Nat.lt_succ_self l)
      · have h: a.1=⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hv |>.2 a ha
        rw [h];exact Nat.lt_succ_self l
    · rw [paperPrefixBlocks,dif_neg hl] at hw
      intro a ha
      exact (ih hw a ha).trans (Nat.lt_succ_self l)

def paperBlockFilter {n:ℕ}(i:Fin n)(w:List (Fin n×Bool)):List (Fin n×Bool):=
  w.filter (fun a=>a.1=i)

theorem paperBlockFilter_append {n:ℕ}(i:Fin n)(u v:List (Fin n×Bool)):
    paperBlockFilter i (u++v)=paperBlockFilter i u++paperBlockFilter i v:=by simp [paperBlockFilter]

theorem paperBlockFilter_nil {n:ℕ}(i:Fin n)(w:List (Fin n×Bool))(h:∀a∈w,a.1≠i):
    paperBlockFilter i w=[]:=by
  unfold paperBlockFilter
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  simp [h a ha]

theorem paperBlockFilter_full {n:ℕ}(i:Fin n)(w:List (Fin n×Bool))(h:∀a∈w,a.1=i):
    paperBlockFilter i w=w:=by
  unfold paperBlockFilter
  exact List.filter_eq_self.mpr (fun a ha=>by simp [h a ha])

theorem paperPrefixBlocks_count {n:ℕ}(m:Fin n→ℕ){l:ℕ}{w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m l)(i:Fin n):
    (paperBlockFilter i w).length=if i.val<l then m i else 0:=by
  induction l generalizing w with
  | zero=>simp [paperPrefixBlocks] at hw;subst w;simp [paperBlockFilter]
  | succ l ih=>
    by_cases hl:l<n
    · rw [paperPrefixBlocks_succ m hl] at hw
      obtain ⟨u,hu,h⟩:=Finset.mem_biUnion.mp hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
      have hV:∀a∈v,a.1=⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hv |>.2
      have hVL:v.length=m ⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hv |>.1
      rw [paperBlockFilter_append,List.length_append,ih hu]
      by_cases he:i.val=l
      · have hI:i=⟨l,hl⟩:=Fin.ext he
        rw [if_neg (by omega),if_pos (by omega),hI,paperBlockFilter_full _ _ hV,hVL,zero_add]
      · have hN:∀a∈v,a.1≠i:=by intro a ha;rw [hV a ha];intro h;exact he (congrArg Fin.val h.symm)
        rw [paperBlockFilter_nil _ _ hN,List.length_nil,add_zero]
        have hh:i.val<l↔i.val<l+1:=by omega
        simp only [hh]
    · rw [paperPrefixBlocks,dif_neg hl] at hw
      rw [ih hw,if_pos (by omega),if_pos (by omega)]

theorem paperPrefixBlocks_degree_injective {n:ℕ}{m d:Fin n→ℕ}{w:List (Fin n×Bool)}
    (hm:w∈paperPrefixBlocks m n)(hd:w∈paperPrefixBlocks d n):m=d:=by
  funext i
  have H:=paperPrefixBlocks_count m hm i
  have H':=paperPrefixBlocks_count d hd i
  rw [if_pos i.isLt] at H H'
  exact H.symm.trans H'

theorem paperPrefixBlocks_images_disjoint {n:ℕ}(m:Fin n→ℕ){l:ℕ}(hl:l<n)
    {u v:List (Fin n×Bool)}(hu:u∈paperPrefixBlocks m l)(hv:v∈paperPrefixBlocks m l)(hne:u≠v):
    Disjoint ((paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩)).image (fun a=>u++a))
      ((paperSignBlock ⟨l,hl⟩ (m ⟨l,hl⟩)).image (fun a=>v++a)):=by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hw₁
  obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hw₂
  have hL:(u++a).length=(v++b).length:=congrArg List.length he.symm
  have hA: a.length= m ⟨l,hl⟩:=(paperSignBlock_mem _ _).mp ha |>.1
  have hB: b.length= m ⟨l,hl⟩:=(paperSignBlock_mem _ _).mp hb |>.1
  simp only [List.length_append,hA,hB] at hL
  have hU:u.length=v.length:=Nat.add_right_cancel hL
  exact hne (by
    have H:=congrArg (List.take u.length) he
    simpa [List.take_append,hU] using H.symm)

end PaperGenerator
end R587
