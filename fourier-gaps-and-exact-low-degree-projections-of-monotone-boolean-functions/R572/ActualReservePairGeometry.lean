module
public import R572.ActualReserveCode
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def pairCoord {n:ℕ} (i:Fin (n/2)) (b:Bool) : Fin n :=
  ⟨2*i.val+(if b then 1 else 0),by have:=i.isLt;split_ifs <;> omega⟩

theorem pairCoord_inj {n:ℕ} {i j:Fin (n/2)} {a b:Bool} (h:pairCoord i a=pairCoord j b) :
    i=j∧a=b := by
  have hEq:=congrArg Fin.val h
  change 2*i.val+(if a then 1 else 0)=2*j.val+(if b then 1 else 0) at hEq
  cases a <;> cases b <;> simp at hEq ⊢ <;> try omega
  all_goals apply Fin.ext <;> omega

theorem pairCoord_div {n:ℕ} (i:Fin (n/2)) (b:Bool) : (pairCoord i b).val/2=i.val := by
  unfold pairCoord
  cases b <;> simp <;> omega

def pairCode {n:ℕ} (a:Cube (n/2)) : Cube n :=
  fun x=>decide (∃i:Fin (n/2),pairCoord i (a i)=x)

theorem pairCode_at {n:ℕ} (a:Cube (n/2)) (i:Fin (n/2)) (b:Bool) :
    pairCode a (pairCoord i b)=true↔a i=b := by
  unfold pairCode
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨rfl,he⟩:=pairCoord_inj h
    exact he
  · intro h
    exact ⟨i,by rw [h]⟩

theorem pairCode_weight {n:ℕ} (a:Cube (n/2)) : weight (pairCode a)=n/2 := by
  unfold weight
  have he:(Finset.univ.filter (fun i:Fin n=>pairCode a i=true))=
      Finset.univ.image (fun i:Fin (n/2)=>pairCoord i (a i)) := by
    ext x
    simp [pairCode]
  rw [he,Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact (pairCoord_inj h).1

def switchCoordinates {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) : Finset (Fin n) := Finset.univ.map e

theorem switchCoordinates_card {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) :
    (switchCoordinates e).card=3*k := by simp [switchCoordinates,Fintype.card_prod,mul_comm]

theorem switchCoordinates_mem {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (x:Fin n) :
    x∈switchCoordinates e↔∃ij,e ij=x := by simp [switchCoordinates]

def affectedPairNums {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) : Finset ℕ :=
  (switchCoordinates e).image (fun x=>x.val/2)

theorem affectedPairNums_card {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) :
    (affectedPairNums e).card≤3*k := (Finset.card_image_le).trans_eq (switchCoordinates_card e)

theorem affectedPair_outside {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (i:Fin (n/2)) (b:Bool)
    (hi:i.val∉affectedPairNums e) : ¬∃ij,e ij=pairCoord i b := by
  intro h
  apply hi
  unfold affectedPairNums
  apply Finset.mem_image.mpr
  exact ⟨pairCoord i b,(switchCoordinates_mem e _).mpr h,pairCoord_div i b⟩

theorem switched_codes_incomparable {n k l d:ℕ} (hk:k≤d) (hl:l≤d)
    (e:Fin k×Fin 3 ↪ Fin n) (f:Fin l×Fin 3 ↪ Fin n)
    (a0:Cube k→Cube (n/2)) (b0:Cube l→Cube (n/2))
    (a u:Cube k) (b v:Cube l)
    (hDist:6*d<(differingCoords (a0 a) (b0 b)).card) :
    ¬switchVertex e (fun a=>pairCode (a0 a)) a u ≤ switchVertex f (fun b=>pairCode (b0 b)) b v ∧
    ¬switchVertex f (fun b=>pairCode (b0 b)) b v ≤ switchVertex e (fun a=>pairCode (a0 a)) a u := by
  let D:=differingCoords (a0 a) (b0 b)
  let E:=affectedPairNums e∪affectedPairNums f
  have hE:E.card≤6*d := by
    have h:=Finset.card_union_le (affectedPairNums e) (affectedPairNums f)
    have h1:=affectedPairNums_card e
    have h2:=affectedPairNums_card f
    unfold E
    omega
  have hInj:Function.Injective (fun i:Fin (n/2)=>i.val):=fun i j h=>Fin.ext h
  have hi:∃i∈D,i.val∉E := by
    by_contra! hh
    have hSub:D.image Fin.val⊆E:=by intro x hx;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx;exact hh i hi
    have h:=Finset.card_le_card hSub
    rw [Finset.card_image_of_injective _ hInj] at h
    change 6*d<D.card at hDist
    omega
  obtain ⟨i,hi,hN⟩:=hi
  have hDiff:(a0 a) i≠(b0 b) i:=(Finset.mem_filter.mp hi).2
  have hne1:i.val∉affectedPairNums e:=fun h=>hN (Finset.mem_union_left _ h)
  have hne2:i.val∉affectedPairNums f:=fun h=>hN (Finset.mem_union_right _ h)
  have h1:∀β:Bool,switchVertex e (fun a=>pairCode (a0 a)) a u (pairCoord i β)=
      pairCode (a0 a) (pairCoord i β):=fun β=>switchVertex_outside e _ a u (affectedPair_outside e i β hne1)
  have h2:∀β:Bool,switchVertex f (fun b=>pairCode (b0 b)) b v (pairCoord i β)=
      pairCode (b0 b) (pairCoord i β):=fun β=>switchVertex_outside f _ b v (affectedPair_outside f i β hne2)
  constructor
  · intro h
    have H:=h (pairCoord i ((a0 a) i))
    rw [h1,h2,(pairCode_at _ _ _).mpr rfl] at H
    have hh:pairCode (b0 b) (pairCoord i ((a0 a) i))=false := by
      cases he:pairCode (b0 b) (pairCoord i ((a0 a) i))
      · rfl
      · exact False.elim (hDiff ((pairCode_at _ _ _).mp he).symm)
    rw [hh] at H
    exact (by decide : ¬((true:Bool)≤false)) H
  · intro h
    have H:=h (pairCoord i ((b0 b) i))
    rw [h1,h2,(pairCode_at _ _ _).mpr rfl] at H
    have hh:pairCode (a0 a) (pairCoord i ((b0 b) i))=false := by
      cases he:pairCode (a0 a) (pairCoord i ((b0 b) i))
      · rfl
      · exact False.elim (hDiff ((pairCode_at _ _ _).mp he))
    rw [hh] at H
    exact (by decide : ¬((true:Bool)≤false)) H

theorem switch_vertex_weight_interval {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:Cube k→Cube (n/2))
    (a b:Cube k) : weight (switchVertex e (fun a=>pairCode (base a)) a b)≤n/2+3*k ∧
      n/2≤weight (switchVertex e (fun a=>pairCode (base a)) a b)+3*k := by
  let X:=positiveSet (switchVertex e (fun a=>pairCode (base a)) a b)
  let Y:=positiveSet (pairCode (base a))
  let E:=switchCoordinates e
  have hEq (i:Fin n) (hi:i∉E):switchVertex e (fun a=>pairCode (base a)) a b i=pairCode (base a) i :=
    switchVertex_outside e _ a b (fun h=>hi ((switchCoordinates_mem e i).mpr h))
  have hX:X⊆Y∪E := by
    intro i hi
    by_cases h:i∈E
    · exact Finset.mem_union_right _ h
    · apply Finset.mem_union_left
      have hT:switchVertex e (fun a=>pairCode (base a)) a b i=true:=(Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(hEq i h).symm ▸ hT⟩
  have hY:Y⊆X∪E := by
    intro i hi
    by_cases h:i∈E
    · exact Finset.mem_union_right _ h
    · apply Finset.mem_union_left
      have hT:pairCode (base a) i=true:=(Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(hEq i h) ▸ hT⟩
  have hBX: X.card≤Y.card+E.card:=(Finset.card_le_card hX).trans (Finset.card_union_le _ _)
  have hBY: Y.card≤X.card+E.card:=(Finset.card_le_card hY).trans (Finset.card_union_le _ _)
  change weight (switchVertex e (fun a=>pairCode (base a)) a b)≤weight (pairCode (base a))+(switchCoordinates e).card at hBX
  change weight (pairCode (base a))≤weight (switchVertex e (fun a=>pairCode (base a)) a b)+(switchCoordinates e).card at hBY
  rw [pairCode_weight,switchCoordinates_card] at hBX hBY
  exact ⟨hBX,hBY⟩

end R572
