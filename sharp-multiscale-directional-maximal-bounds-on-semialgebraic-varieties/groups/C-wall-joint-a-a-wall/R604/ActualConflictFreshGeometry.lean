module
public import R604.ActualConflictBinomialWeighted

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

def oldMarkLift {β:Type*}{r B:ℕ}:MarkName β B→MarkName (β⊕Fin r) B
  | .inl a=>.inl a
  | .inr (i,m)=>.inr (.inl i,m)

def freshMarkLift {β:Type*}{r B:ℕ}(p:Fin r×Fin B):MarkName (β⊕Fin r) B:=
  .inr (.inr p.1,p.2)

theorem freshMarkLift_injective {β:Type*}{r B:ℕ}:Function.Injective (freshMarkLift (β:=β) (r:=r) (B:=B)):=by
  rintro ⟨i,m⟩ ⟨i',m'⟩ h
  simp [freshMarkLift] at h
  simp [h.1,h.2]

def fullMarkSample {Ω β:Type*}{r:ℕ}(x:β→Ω)(y:Fin r→Ω):β⊕Fin r→Ω:=Sum.elim x y

theorem FiniteMarkFamily.old_lift_present {β Ω κ:Type*}[Fintype β][DecidableEq β]{r B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(j:ℕ)(a:MarkName β B):
    oldMarkLift (r:=r) a∈D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j↔
      a∈D.samplePresent (Finset.univ:Finset β) (fun i=>x i.val) j:=by
  cases a with
  | inl a=>simp [oldMarkLift,FiniteMarkFamily.samplePresent]
  | inr p=>rcases p with ⟨i,m⟩;simp [oldMarkLift,FiniteMarkFamily.samplePresent,markInput,fullMarkSample]

theorem FiniteMarkFamily.old_lift_key {β Ω κ:Type*}[Fintype β][DecidableEq β]{r B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(j:ℕ)(a:MarkName β B):
    D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (oldMarkLift (r:=r) a)=
      D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j a:=by
  cases a with
  | inl a=>rfl
  | inr p=>rcases p with ⟨i,m⟩;simp [oldMarkLift,FiniteMarkFamily.sampleKey,markInput,fullMarkSample]

theorem FiniteMarkFamily.fresh_lift_present {β Ω κ:Type*}[Fintype β][DecidableEq β]{r B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(j:ℕ)(i:Fin r)(m:Fin B):
    freshMarkLift (β:=β) (i,m)∈D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j↔D.existsAt (y i) j m:=by
  simp [freshMarkLift,FiniteMarkFamily.samplePresent,markInput,fullMarkSample]

theorem FiniteMarkFamily.fresh_lift_key {β Ω κ:Type*}[Fintype β][DecidableEq β]{r B:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(j:ℕ)(i:Fin r)(m:Fin B):
    D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (freshMarkLift (β:=β) (i,m))=D.key (y i) j m:=by
  simp [freshMarkLift,FiniteMarkFamily.sampleKey,markInput,fullMarkSample]

def allFreshMarks (β:Type*)[DecidableEq β](r B:ℕ):Finset (MarkName (β⊕Fin r) B):=
  (Finset.univ:Finset (Fin r×Fin B)).image freshMarkLift

def conflictFreshMarks {β Ω:Type*}[DecidableEq β]{r:ℕ}(B:ℕ)(S:Set Ω)(y:Fin r→Ω):Finset (MarkName (β⊕Fin r) B):=
  (((Finset.univ:Finset (Fin r)).filter (fun i=>y i∈S)).product (Finset.univ:Finset (Fin B))).image freshMarkLift

theorem conflictFreshMarks_card {β Ω:Type*}[DecidableEq β]{r:ℕ}(B:ℕ)(S:Set Ω)(y:Fin r→Ω):
    (conflictFreshMarks (β:=β) B S y).card=conflictCount S y*B:=by
  unfold conflictFreshMarks conflictCount
  rw [Finset.card_image_of_injective _ freshMarkLift_injective]
  simp [Finset.card_product]

theorem conflictFreshMarks_sub {β Ω:Type*}[DecidableEq β]{r:ℕ}(B:ℕ)(S:Set Ω)(y:Fin r→Ω):
    conflictFreshMarks (β:=β) B S y⊆allFreshMarks β r B:=by
  exact Finset.image_subset_image (Finset.subset_univ _)

theorem markRank_key_le {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (k:α→κ){a b:α}(h:markRank k a<markRank k b):k a≤k b:=by
  have H:=(markRank_lt_iff k a b).mp h
  rw [markOrderKey,markOrderKey,Prod.Lex.toLex_lt_toLex] at H
  rcases H with H|H
  · exact H.le
  · exact H.1.le

/-- Under actual absence of equal priority keys with old endpoints,
every inserted fresh mark comes from an object with a genuine
strict-key conflict somewhere in the original old column string.
Hence the clipped arrangements from all fresh and conflicting
fresh objects coincide exactly. -/
theorem FiniteMarkFamily.fresh_clipped_eq {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {r B L:ℕ}(D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B)
    (hNoTie:∀j∈Finset.Icc c.1.val c.2.1.val,∀i:Fin r,∀m:Fin B,
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.1∧
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.2)
    (j:ℕ)(hj:j∈Finset.Icc c.1.val c.2.1.val):
    clippedMarks (D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j)
      (markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j))
        (allFreshMarks β r B) (oldMarkLift c.2.2.1) (oldMarkLift c.2.2.2)=
    clippedMarks (D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j)
      (markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j))
        (conflictFreshMarks (β:=β) B (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c) y)
        (oldMarkLift c.2.2.1) (oldMarkLift c.2.2.2):=by
  let A:=D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j
  let k:=D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j
  let u:=oldMarkLift (r:=r) c.2.2.1
  let v:=oldMarkLift (r:=r) c.2.2.2
  let F:=allFreshMarks β r B
  let S:=D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c
  let G:=conflictFreshMarks (β:=β) B S y
  change clippedMarks A (markRank k) F u v=clippedMarks A (markRank k) G u v
  ext a
  by_cases h1:a=u
  · simp [h1,clippedMarks]
  by_cases h2:a=v
  · simp [h2,clippedMarks]
  rw [clippedMarks_mem_regular h1 h2,clippedMarks_mem_regular h1 h2]
  constructor
  · rintro ⟨ha,hF,hl,hr⟩
    obtain ⟨⟨i,m⟩,_,rfl⟩:=Finset.mem_image.mp hF
    have hP:D.existsAt (y i) j m:=(D.fresh_lift_present x y j i m).mp ha
    have hL:=markRank_key_le k hl
    have hR:=markRank_key_le k hr
    change D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (oldMarkLift c.2.2.1)≤
      D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (freshMarkLift (i,m)) at hL
    change D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (freshMarkLift (i,m))≤
      D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) j (oldMarkLift c.2.2.2) at hR
    rw [D.old_lift_key,D.fresh_lift_key] at hL
    rw [D.fresh_lift_key,D.old_lift_key] at hR
    have hS:y i∈S:=⟨j,hj,m,hP,lt_of_le_of_ne hL (hNoTie j hj i m).1.symm,lt_of_le_of_ne hR (hNoTie j hj i m).2⟩
    refine ⟨ha,Finset.mem_image.mpr ⟨(i,m),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩,Finset.mem_univ _⟩,rfl⟩,hl,hr⟩
  · rintro ⟨ha,hG,hl,hr⟩
    exact ⟨ha,conflictFreshMarks_sub B S y hG,hl,hr⟩

end
end R604
