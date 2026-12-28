module
public import R572.ActualEntropySampling
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def sampleCost {n:ℕ} (U:Finset (Cube n)) (f:BoolFunction n):ℕ:=U.card+(undecided U f).card
def shortCodeFunctions {n:ℕ} (F:Finset (BoolFunction n)) (U:Finset (Cube n)) (K:ℕ):Finset (BoolFunction n):=
  F.filter (fun f=>sampleCost U f≤K)
def recordFiber {n:ℕ} (G:Finset (BoolFunction n)) (U:Finset (Cube n)) (r:↥U→Bool):Finset (BoolFunction n):=
  G.filter (fun f=>∀y:↥U,f y.val=r y)

theorem recordFiber_card_bound {n:ℕ} (F:Finset (BoolFunction n)) (hF:∀f∈F,Monotone f)
    (U:Finset (Cube n)) (K:ℕ) (r:↥U→Bool) :
    (recordFiber (shortCodeFunctions F U K) U r).card≤2^(K-U.card) := by
  let G:=recordFiber (shortCodeFunctions F U K) U r
  by_cases hG:G.Nonempty
  · obtain ⟨f0,h0⟩:=hG
    have hCost:sampleCost U f0≤K := (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
    have hUF:U.card≤K:=by unfold sampleCost at hCost;omega
    let V:=undecided U f0
    let map (f:↥G):↥V→Bool:=fun x=>f.val x.val
    have hmono (f:↥G):Monotone f.val := hF _ (Finset.mem_filter.mp (Finset.mem_filter.mp f.property).1).1
    have hf0:Monotone f0:=hF _ (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).1
    have hRecord (f:↥G) (y:Cube n) (hy:y∈U): f.val y=f0 y := by
      have h1:∀ y:↥U,f.val y.val=r y := (Finset.mem_filter.mp f.property).2
      have h2:∀ y:↥U,f0 y.val=r y := (Finset.mem_filter.mp h0).2
      exact (h1 ⟨y,hy⟩).trans (h2 ⟨y,hy⟩).symm
    have hInj:Function.Injective map := by
      intro f g he
      apply Subtype.ext
      funext x
      by_cases hx:x∈V
      · exact congrFun he ⟨x,hx⟩
      · have hEx:∃y∈U,certifies f0 x y := by
          by_contra! h
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ⟨y,hy,hC⟩=>h y hy hC⟩)
        obtain ⟨y,hy,hC⟩:=hEx
        have h1:=certificate_same_value hf0 (hmono f) hC (hRecord f y hy).symm
        have h2:=certificate_same_value hf0 (hmono g) hC (hRecord g y hy).symm
        exact h1.symm.trans h2
    have hC:=Fintype.card_le_of_injective map hInj
    simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] at hC
    have hV:V.card≤K-U.card:=by unfold V sampleCost at *;omega
    exact hC.trans (Nat.pow_le_pow_right (by decide : 0<2) hV)
  · have he:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hG
    change G.card≤_
    rw [he,Finset.card_empty]
    exact Nat.zero_le _

theorem shortCodeFunctions_card {n:ℕ} (F:Finset (BoolFunction n)) (hF:∀f∈F,Monotone f)
    (U:Finset (Cube n)) (K:ℕ) : (shortCodeFunctions F U K).card≤2^K := by
  let G:=shortCodeFunctions F U K
  by_cases hU:U.card≤K
  · have he:G=Finset.univ.biUnion (recordFiber G U) := by
      ext f
      constructor
      · intro hf
        exact Finset.mem_biUnion.mpr ⟨fun y:↥U=>f y.val,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hf,fun _=>rfl⟩⟩
      · intro hf
        obtain ⟨r,_,hr⟩:=Finset.mem_biUnion.mp hf
        exact (Finset.mem_filter.mp hr).1
    change G.card≤_
    rw [he]
    calc
      _ ≤ ∑ r:↥U→Bool,(recordFiber G U r).card := Finset.card_biUnion_le
      _ ≤ ∑ r:↥U→Bool,2^(K-U.card) := Finset.sum_le_sum fun r _=>recordFiber_card_bound F hF U K r
      _=2^U.card*2^(K-U.card) := by simp [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
      _=_ := by rw [←pow_add];congr 1;omega
  · have hEmpty:G=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have h:= (Finset.mem_filter.mp hf).2
      unfold sampleCost at h
      omega
    change G.card≤_
    rw [hEmpty,Finset.card_empty]
    exact Nat.zero_le _

end R572
