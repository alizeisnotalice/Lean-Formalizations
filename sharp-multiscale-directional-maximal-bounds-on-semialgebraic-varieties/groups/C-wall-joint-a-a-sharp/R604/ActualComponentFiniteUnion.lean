module
public import R604.ActualRankedRootLocal

@[expose] public section
namespace R604
open Set
noncomputable section
universe u

theorem actual_component_of_subset_eq {X:Type u}[TopologicalSpace X]
    {A B:Set X}(hSub:A⊆B){x y:X}(hx:x∈A)
    (h:connectedComponentIn A x=connectedComponentIn A y):
    connectedComponentIn B x=connectedComponentIn B y:=by
  have hh:x∈connectedComponentIn A y:=h ▸ mem_connectedComponentIn hx
  exact (connectedComponentIn_eq (connectedComponentIn_mono y hSub hh)).symm

theorem actual_components_finite_union {X:Type u}[TopologicalSpace X]{ι:Type*}
    (I:Finset ι)(F:ι→Set X)(N:ℕ)
    (hFin:∀i∈I,Finite (actualTopologicalComponents (F i)))
    (hCount:∀i∈I,Nat.card (actualTopologicalComponents (F i))≤N):
    Finite (actualTopologicalComponents (⋃i∈I,F i))∧
      Nat.card (actualTopologicalComponents (⋃i∈I,F i))≤I.card*N:=by
  classical
  let Y:=⋃i∈I,F i
  let C:=actualTopologicalComponents Y
  let B:=fun i:I=>actualTopologicalComponents (F i)
  have hRep:∀K:C,∃i:I,∃x∈F i.val,K.val=connectedComponentIn Y x:=by
    intro K
    obtain ⟨x,hx,hEq⟩:=K.property
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
    exact ⟨⟨i,hi⟩,x,hx,hEq⟩
  choose idx rep hr heq using hRep
  let f:C→Σi:I,B i:=fun K=>⟨idx K,⟨connectedComponentIn (F (idx K).val) (rep K),rep K,hr K,rfl⟩⟩
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    rw [heq K,heq K']
    have hi:idx K=idx K':=congrArg Sigma.fst h
    have hVal:connectedComponentIn (F (idx K).val) (rep K)=connectedComponentIn (F (idx K').val) (rep K'):=by
      let hAux:∀v:Σi:I,B i,Set X:=fun v=>v.2.val
      simpa [f,hAux] using congrArg hAux h
    have hSub:F (idx K).val⊆Y:=fun x hx=>mem_iUnion₂.mpr ⟨_,(idx K).property,hx⟩
    apply actual_component_of_subset_eq hSub (hr K)
    exact hVal.trans (by rw [hi])
  letI (i:I):Finite (B i):=hFin i.val i.property
  letI (i:I):Fintype (B i):=Fintype.ofFinite (B i)
  haveI:Finite C:=Finite.of_injective f hf
  letI:Fintype C:=Fintype.ofFinite C
  refine ⟨inferInstance,?_⟩
  have H:=Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sigma] at H
  change Nat.card C≤_
  rw [Nat.card_eq_fintype_card]
  calc
    _≤∑i:I,Fintype.card (B i):=H
    _≤∑_i:I,N:=by
      apply Finset.sum_le_sum
      intro i _
      rw [←Nat.card_eq_fintype_card]
      exact hCount i.val i.property
    _=I.card*N:=by simp

end
end R604
