module
public import R587.ActualGroupSupport
public import R587.ActualWordReduction
@[expose] public section
noncomputable section
namespace R587
open Set FreeGroup
variable {L:Type*}[DecidableEq L]

def freeLetterFactor (f:L→ℕ)(i:ℕ):Subgroup (FreeGroup L):=
  (FreeGroup.map (fun a:{x:L//f x=i}=>a.val)).range

theorem freeMap_toWord {B:Type*}[DecidableEq B](f:L→B)(hf:Function.Injective f)(g:FreeGroup L):
    (FreeGroup.map f g).toWord=g.toWord.map (fun x=>(f x.1,x.2)):=by
  conv_lhs=>rw [←show FreeGroup.mk g.toWord=g from FreeGroup.mk_toWord,freeMap_mk,FreeGroup.toWord_mk,cleanWord_reduce _ (cleanWord_map_inj f hf _ (toWord_cleanWord g))]

theorem freeLetterFactor_word (f:L→ℕ)(i:ℕ){g:FreeGroup L}(hg:g∈freeLetterFactor f i):
    ∀a∈g.toWord,f a.1=i:=by
  obtain ⟨v,rfl⟩:=hg
  rw [freeMap_toWord _ Subtype.val_injective]
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  exact b.1.property

theorem freeLetterFactor_of_word (f:L→ℕ)(i:ℕ){g:FreeGroup L}
    (hg:∀a∈g.toWord,f a.1=i):g∈freeLetterFactor f i:=by
  let w:SignedWord {x:L//f x=i}:=g.toWord.pmap (fun a ha=>(⟨a.1,ha⟩,a.2)) hg
  refine ⟨FreeGroup.mk w,?_⟩
  rw [freeMap_mk]
  have H: w.map (fun a=>((a.1:{x:L//f x=i}).val,a.2))=g.toWord:=by
    unfold w
    simp only [List.map_pmap]
    simp only [Prod.eta]
    have Haux (l:SignedWord L)(h:∀a∈l,f a.1=i):l.pmap (fun a _=>a) h=l:=by
      induction l with
      | nil=>rfl
      | cons a l ih=>
        simp only [List.pmap_cons]
        congr 1
        exact ih _
    exact Haux _ hg
  rw [H,FreeGroup.mk_toWord]

theorem freeLetterFactor_of (f:L→ℕ)(a:L):FreeGroup.of a∈freeLetterFactor f (f a):=
  ⟨FreeGroup.of ⟨a,rfl⟩,by rw [FreeGroup.map.of]⟩

theorem freeLetterFactors_concat_clean (f:L→ℕ)(w:List (ℕ×FreeGroup L))
    (hw:∀x∈w,x.2∈freeLetterFactor f x.1∧x.2≠1)(hc:w.IsChain (fun a b=>a.1≠b.1)):
    cleanWord ((w.map (fun a=>a.2.toWord)).flatten)∧
    (∀a∈w.head?,∀b∈((w.map (fun x=>x.2.toWord)).flatten).head?,f b.1=a.1):=by
  induction w with
  | nil=>simp [cleanWord]
  | cons a w ih=>
    have ha:=hw a (by simp)
    have hne:a.2.toWord≠[]:=fun h=>ha.2 (FreeGroup.toWord_eq_nil_iff.mp h)
    have hh:=ih (fun x hx=>hw x (List.mem_cons_of_mem _ hx)) hc.tail
    change cleanWord (a.2.toWord++(w.map (fun x=>x.2.toWord)).flatten)∧
      (∀a'∈some a,∀b∈(a.2.toWord++(w.map (fun x=>x.2.toWord)).flatten).head?,f b.1=a'.1)
    constructor
    · apply cleanWord_append (toWord_cleanWord _) hh.1
      intro x hx y hy H
      have hxE:=freeLetterFactor_word f a.1 ha.1 x (List.mem_of_mem_getLast? hx)
      cases w with
      | nil=>simp at hy
      | cons b w=>
        have hyE:=hh.2 b (by simp) y hy
        have hne:= (List.isChain_cons_cons.mp hc).1
        apply hne
        have H':y.1=x.1:=by rw [H];rfl
        rw [←hxE,←hyE,H']
    · intro a' ha' b hb
      have he:a'=a:= (Option.mem_some_iff.mp ha').symm
      rw [he]
      rw [List.head?_append_of_ne_nil _ hne] at hb
      exact freeLetterFactor_word f a.1 ha.1 b (List.mem_of_mem_head? hb)

theorem freeLetterFactors_prod_mk (w:List (ℕ×FreeGroup L)):
    (w.map Prod.snd).prod=FreeGroup.mk ((w.map (fun a=>a.2.toWord)).flatten):=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.flatten_cons,←FreeGroup.mul_mk,FreeGroup.mk_toWord]

theorem freeLetterFactors_independent (f:L→ℕ):GroupFreeSubgroups (freeLetterFactor f):=by
  intro w hn hw hc h
  have hC:= (freeLetterFactors_concat_clean f w hw hc).1
  rw [freeLetterFactors_prod_mk] at h
  have H:=congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_mk,cleanWord_reduce _ hC,FreeGroup.toWord_one] at H
  cases w with
  | nil=>contradiction
  | cons a w=>
    change a.2.toWord++(w.map (fun x=>x.2.toWord)).flatten=[] at H
    exact (hw a (by simp)).2 (FreeGroup.toWord_eq_nil_iff.mp (List.append_eq_nil_iff.mp H).1)

end R587
