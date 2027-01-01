module
public import R587.PublicPaperVocabulary
public import R587.ActualGroupCore
@[expose] public section
noncomputable section
namespace R587
open FreeGroup Finset
set_option maxHeartbeats 1000000
-- R587.SignedWord is defined in the literal public mathematical vocabulary.
-- R587.flipLetter is defined in the literal public mathematical vocabulary.
variable {G:Type*} [DecidableEq G]

/-- The actual reduction condition on the signed generator list. -/
def cleanWord (w:SignedWord G):Prop:=w.IsChain (fun a b=>b≠flipLetter a)

theorem reduce_cleanWord (w:SignedWord G):cleanWord (FreeGroup.reduce w):=by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l₁ l₂ h hab
  subst b
  rcases a with ⟨a,e⟩
  exact FreeGroup.reduce.not (by simpa [flipLetter] using h)

theorem cleanWord_reduce (w:SignedWord G)(hw:cleanWord w):FreeGroup.reduce w=w:=by
  induction w with
  | nil=>rfl
  | cons a as ih =>
    have ha:=show as.IsChain (fun a b=>b≠flipLetter a) from hw.tail
    rw [FreeGroup.reduce.cons,ih ha]
    cases as with
    | nil=>rfl
    | cons b bs =>
      have hn:b≠flipLetter a:=(List.isChain_cons_cons.mp hw).1
      rcases a with ⟨a,e⟩
      rcases b with ⟨b,f⟩
      cases e <;> cases f <;> by_cases h:a=b <;> simp_all [flipLetter]

theorem toWord_cleanWord (g:FreeGroup G):cleanWord g.toWord:=by
  rw [←FreeGroup.reduce_toWord g]
  exact reduce_cleanWord _

theorem cleanWord_invRev (w:SignedWord G)(h:cleanWord w):cleanWord (FreeGroup.invRev w):=by
  have H:FreeGroup.reduce (FreeGroup.invRev w)=FreeGroup.invRev w:=by
    rw [FreeGroup.reduce_invRev,cleanWord_reduce w h]
  rw [←H]
  exact reduce_cleanWord _

theorem norm_mk_clean (w:SignedWord G)(h:cleanWord w):FreeGroup.norm (FreeGroup.mk w)=w.length:=by
  rw [FreeGroup.norm,FreeGroup.toWord_mk,cleanWord_reduce w h]

theorem cleanWord_append {a b:SignedWord G}(ha:cleanWord a)(hb:cleanWord b)
    (h:∀x∈a.getLast?,∀y∈b.head?,y≠flipLetter x):cleanWord (a++b):=
  List.IsChain.append ha hb h

/-- Signed word products for any genuine target group homomorphism. -/
def imageWord {H:Type*}[Group H](f:G→H)(w:SignedWord G):H:=
  (w.map fun a=>cond a.2 (f a.1) (f a.1)⁻¹).prod

theorem imageWord_is_lift {H:Type*}[Group H](f:G→H)(w:SignedWord G):
    FreeGroup.lift f (FreeGroup.mk w)=imageWord f w:=
  FreeGroup.lift_mk

/-- A completely arbitrary injective generator map preserves the true
reduced signed word and its length. -/
theorem cleanWord_map_inj {H:Type*}[DecidableEq H](f:G→H)(hf:Function.Injective f)
    (w:SignedWord G)(hw:cleanWord w):
    cleanWord (w.map (fun a=>(f a.1,a.2))) :=by
  unfold cleanWord at hw ⊢
  rw [List.isChain_map]
  apply hw.imp
  intro a b hab he
  apply hab
  rcases a with ⟨a,s⟩;rcases b with ⟨b,t⟩
  simp only [flipLetter,Prod.mk.injEq] at he ⊢
  exact ⟨hf he.1,he.2⟩

theorem freeMap_mk {H:Type*}(f:G→H)(w:SignedWord G):
    FreeGroup.map f (FreeGroup.mk w)=FreeGroup.mk (w.map (fun a=>(f a.1,a.2))) :=
  FreeGroup.map.mk

theorem freeMap_norm {H:Type*}[DecidableEq H](f:G→H)(hf:Function.Injective f)(g:FreeGroup G):
    FreeGroup.norm (FreeGroup.map f g)=FreeGroup.norm g:=by
  calc
    _=FreeGroup.norm (FreeGroup.map f (FreeGroup.mk g.toWord)):=by rw [FreeGroup.mk_toWord]
    _=(g.toWord.map (fun a=>(f a.1,a.2))).length:=by
      rw [freeMap_mk,norm_mk_clean _ (cleanWord_map_inj f hf _ (toWord_cleanWord g))]
    _=FreeGroup.norm g:=by simp [FreeGroup.norm]
end R587
