module
public import R532.ActualCFJLZHeavyTubeGlobal

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Choose one actual label per retained center. Injectivity of the
center index is a consequence, not a premise on the chosen tube list. -/
def chosenLabelList {α:Type*}(key:α→ℕ)(F:Finset α)(L:Finset ℕ)
    (P:ℕ→α→Prop)(h:∀i∈L,∃t∈F,key t=i ∧ P i t):Finset α :=
  L.attach.image (fun i=>Classical.choose (h i.1 i.2))

theorem chosenLabelList_props {α:Type*}(key:α→ℕ)(F:Finset α)(L:Finset ℕ)
    (P:ℕ→α→Prop)(h:∀i∈L,∃t∈F,key t=i ∧ P i t):
    let C:=chosenLabelList key F L P h
    C⊆F ∧ C.card=L.card ∧ Set.InjOn key (↑C:Set α) ∧
      (∀t∈C,key t∈L ∧ P (key t) t) ∧
      (∀t∈L,∃a∈C,key a=t) :=by
  dsimp
  let f:=fun i:↥L=>Classical.choose (h i.1 i.2)
  have hf:∀i:↥L,f i∈F ∧ key (f i)=i.1 ∧ P i.1 (f i) :=
    fun i=>Classical.choose_spec (h i.1 i.2)
  have hinj:Function.Injective f:=by
    intro i j hij
    apply Subtype.ext
    rw [←(hf i).2.1,←(hf j).2.1,hij]
  have hC:chosenLabelList key F L P h=L.attach.image f:=rfl
  rw [hC]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    exact (hf i).1
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_attach]
  · intro t ht u hu htu
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hu
    have he:i=j:=Subtype.ext (by simpa only [(hf i).2.1,(hf j).2.1] using htu)
    rw [he]
  · intro t ht
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
    rw [(hf i).2.1]
    exact ⟨i.2,(hf i).2.2⟩
  · intro i hi
    exact ⟨f ⟨i,hi⟩,Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,rfl⟩,(hf ⟨i,hi⟩).2.1⟩

theorem chosenLabelList_filter_card {α:Type*}(key:α→ℕ)(F:Finset α)(L:Finset ℕ)
    (P:ℕ→α→Prop)(h:∀i∈L,∃t∈F,key t=i ∧ P i t)(Q:ℕ→Prop):
    ((chosenLabelList key F L P h).filter (fun t=>Q (key t))).card =
      (L.filter Q).card :=by
  let C:=chosenLabelList key F L P h
  have hh:=chosenLabelList_props key F L P h
  have hinj: Set.InjOn key (↑(C.filter (fun t=>Q (key t))):Set α):=
    hh.2.2.1.mono (by intro t ht;exact (Finset.mem_filter.mp ht).1)
  have himage:(C.filter (fun t=>Q (key t))).image key=L.filter Q:=by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(hh.2.2.2.1 t (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩
    · intro hi
      obtain ⟨t,ht,hkey⟩:=hh.2.2.2.2 i (Finset.mem_filter.mp hi).1
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,by rw [hkey];exact (Finset.mem_filter.mp hi).2⟩,hkey⟩
  rw [←himage,Finset.card_image_of_injOn hinj]

/-- Passing from the true finite frequency list to any measurable
pointwise lists of one matching label each. No choice of slope is
performed independently of the given center list. -/
theorem actualLabelList_family {α X:Type*}(key:α→ℕ)(F:Finset α)
    (B:Set X)(L:X→Finset ℕ)(P:X→ℕ→α→Prop)
    (h:∀z∈B,∀i∈L z,∃t∈F,key t=i ∧ P z i t):
    ∃C:X→Finset α,∀z∈B,
      C z⊆F ∧ (C z).card=(L z).card ∧ Set.InjOn key (↑(C z):Set α) ∧
      (∀t∈C z,key t∈L z ∧ P z (key t) t) ∧
      (∀Q:ℕ→Prop,((C z).filter (fun t=>Q (key t))).card=((L z).filter Q).card) :=by
  let C:=fun z=>if hz:z∈B then chosenLabelList key F (L z) (P z) (h z hz) else ∅
  refine ⟨C,?_⟩
  intro z hz
  simp only [C,dif_pos hz]
  have H:=chosenLabelList_props key F (L z) (P z) (h z hz)
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,fun Q=>chosenLabelList_filter_card key F (L z) (P z) (h z hz) Q⟩

end R532.CFJLZSelection
