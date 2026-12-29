module
public import Mathlib

@[expose] public section
namespace R532
open Finset
open scoped Classical BigOperators
noncomputable section

def wwShift {G:Type*} [DecidableEq G] [AddCommGroup G] (q:G) (P:Finset G):Finset G :=
  P.image (fun x=>x+q)

theorem wwShift_card {G:Type*} [DecidableEq G] [AddCommGroup G] (q:G) (P:Finset G):
    (wwShift q P).card=P.card:=
  Finset.card_image_of_injective _ (fun _ _ h=>add_right_cancel h)

theorem wwShift_hit {G:Type*} [DecidableEq G] [AddCommGroup G] (q:G) (P B:Finset G):
    ((wwShift q P).filter (fun z=>z∈B)).card =
      (P.filter (fun z=>z+q∈B)).card:=by
  classical
  have H:(wwShift q P).filter (fun z=>z∈B) = wwShift q (P.filter (fun z=>z+q∈B)):=by
    ext z
    simp only [wwShift,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,⟨hx,hz⟩,rfl⟩
    · rintro ⟨x,⟨hx,hz⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hz⟩
  rw [H,wwShift_card]

/-- The finite double count behind translate sampling. No probabilistic
existence assumption; distinct translations independently hit at most
the cardinality of the fixed bad set. -/
theorem wwShift_average_hits {G:Type*} [DecidableEq G] [AddCommGroup G] (P S B:Finset G):
    (∑q∈S,((wwShift q P).filter (fun z=>z∈B)).card) ≤ P.card*B.card:=by
  classical
  simp_rw [wwShift_hit,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑x∈P,B.card := by
      apply Finset.sum_le_sum
      intro x hx
      rw [←Finset.card_filter]
      calc
        _ = ((S.filter (fun q=>x+q∈B)).image (fun q=>x+q)).card :=
          (Finset.card_image_of_injective _ (fun _ _ h=>add_left_cancel h)).symm
        _ ≤ _ := Finset.card_le_card (by
          intro z hz
          obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
          exact (Finset.mem_filter.mp hq).2)
    _ = _ := by simp

/-- A translation with at least half its points avoiding B, from an
actual finite set of translations. -/
theorem wwShift_exists_avoid {G:Type*} [DecidableEq G] [AddCommGroup G] (P S B:Finset G)
    (hS:S.Nonempty)(hB:2*B.card≤S.card):
    ∃q∈S,P.card≤2*((wwShift q P)\B).card:=by
  classical
  by_contra! h
  have H:∀q∈S,P.card < 2*((wwShift q P).filter (fun z=>z∈B)).card:=by
    intro q hq
    have hEq:=Finset.card_filter_add_card_filter_not (s:=wwShift q P) (fun z=>z∈B)
    rw [wwShift_card] at hEq
    have hDiff:((wwShift q P).filter (fun z=>z∉B))=(wwShift q P)\B:=by ext z;simp
    rw [hDiff] at hEq
    have hq':2*((wwShift q P)\B).card < P.card:=h q hq
    omega
  have hh: S.card*P.card < ∑q∈S,2*((wwShift q P).filter (fun z=>z∈B)).card :=by
    calc
      S.card*P.card = ∑q∈S,P.card := by simp
      _ < _ := Finset.sum_lt_sum (fun q hq=>(H q hq).le) (by obtain ⟨q,hq⟩:=hS;exact ⟨q,hq,H q hq⟩)
  rw [←Finset.mul_sum] at hh
  have hb:=Nat.mul_le_mul_left 2 (wwShift_average_hits P S B)
  have hc:=Nat.mul_le_mul_left P.card hB
  have hC : 2*(P.card*B.card) ≤ S.card*P.card := by
    calc
      _ = P.card*(2*B.card) := by ring
      _ ≤ P.card*S.card := hc
      _ = _ := Nat.mul_comm _ _
  exact (not_lt_of_ge (hb.trans hC)) hh

end
end R532
