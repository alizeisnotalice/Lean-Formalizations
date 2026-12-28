module
public import R564R566.FiniteRecGeneral
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime]

def multiplier (H:ℕ) (j:Fin H) : ℤ := (j.val:ℤ)+1

def multiplierResidue (H:ℕ) (j:Fin H) : ZMod p := (j.val+1:ℕ)

theorem bad_multiplier_card (H:ℕ) :
    ((univ : Finset (Fin H)).filter fun j=>multiplierResidue (p:=p) H j=0).card=H/p := by
  classical
  let S := (univ : Finset (Fin H)).filter fun j=>multiplierResidue (p:=p) H j=0
  let e : {j : Fin H // j∈S} ≃ Fin (H/p) := by
    have hp : 0<p := (Fact.out : p.Prime).pos
    let f : {j : Fin H // j∈S}→Fin (H/p) := fun j=>⟨(j.val.val+1)/p-1,by
      have hd : p∣j.val.val+1 := (ZMod.natCast_eq_zero_iff _ _).mp (mem_filter.mp j.property).2
      have hD : 1≤(j.val.val+1)/p := by
        obtain ⟨k,hk⟩:=hd
        rw [hk,Nat.mul_div_cancel_left _ hp]
        by_contra! hn
        have hk0 : k=0 := by omega
        rw [hk0,mul_zero] at hk
        omega
      have hm : (j.val.val+1)/p≤H/p := Nat.div_le_div_right (by omega)
      omega⟩
    let g : Fin (H/p)→{j : Fin H // j∈S} := fun t=>⟨⟨p*(t.val+1)-1,by
      have ht : t.val+1≤H/p := by omega
      have hprod : p*(t.val+1)≤H := (Nat.mul_le_mul_left p ht).trans (Nat.mul_div_le H p)
      have hpos : 0<p*(t.val+1) := by positivity
      omega⟩, by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change ((p*(t.val+1)-1+1:ℕ):ZMod p)=0
      rw [Nat.sub_add_cancel (show 1≤p*(t.val+1) by exact Nat.succ_le_of_lt (Nat.mul_pos hp (Nat.succ_pos _))),ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right _ _⟩
    refine ⟨f,g,?_,?_⟩
    · intro j
      have hd : p∣j.val.val+1 := (ZMod.natCast_eq_zero_iff _ _).mp (mem_filter.mp j.property).2
      have he : p*((j.val.val+1)/p)=j.val.val+1 := Nat.mul_div_cancel' hd
      have hD : 1≤(j.val.val+1)/p := by
        by_contra! hn
        have hz : (j.val.val+1)/p=0 := Nat.lt_one_iff.mp hn
        rw [hz,mul_zero] at he
        omega
      apply Subtype.ext; apply Fin.ext
      change p*((j.val.val+1)/p-1+1)-1=j.val.val
      rw [Nat.sub_add_cancel hD,he]; omega
    · intro t
      apply Fin.ext
      change (p*(t.val+1)-1+1)/p-1=t.val
      rw [Nat.sub_add_cancel (show 1≤p*(t.val+1) by exact Nat.succ_le_of_lt (Nat.mul_pos hp (Nat.succ_pos _))),Nat.mul_div_cancel_left _ hp]; omega
  have he := Fintype.card_congr e
  simpa [Fintype.card_coe] using he

theorem uniform_multiplier_factor (H:ℕ) (hH:0<H) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) :
    (∑j:Fin H,if multiplierResidue (p:=p) H j=0 then (1:ℝ) else ρ)/(H:ℝ) ≤ (1+ρ)/2 := by
  classical
  let S := (univ : Finset (Fin H)).filter fun j=>multiplierResidue (p:=p) H j=0
  let T := (univ : Finset (Fin H)).filter fun j=>multiplierResidue (p:=p) H j≠0
  have hcard : S.card=H/p := bad_multiplier_card (p:=p) H
  have hST : S.card+T.card=H := by
    change ((univ : Finset (Fin H)).filter (fun j=>multiplierResidue (p:=p) H j=0)).card+
      ((univ : Finset (Fin H)).filter fun j=>¬multiplierResidue (p:=p) H j=0).card=H
    rw [card_filter_add_card_filter_not]; simp
  have hp2 : 2≤p := (Fact.out : p.Prime).two_le
  have hb : 2*S.card≤H := by rw [hcard]; exact (Nat.mul_le_mul_right _ hp2).trans (Nat.mul_div_le H p)
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have he : (∑j:Fin H,if multiplierResidue (p:=p) H j=0 then (1:ℝ) else ρ)=(S.card:ℝ)+(T.card:ℝ)*ρ := by
    rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun j:Fin H=>multiplierResidue (p:=p) H j=0)]
    change (∑j∈S,(if multiplierResidue (p:=p) H j=0 then (1:ℝ) else ρ))+(∑j∈T,if multiplierResidue (p:=p) H j=0 then (1:ℝ) else ρ)=_
    congr 1
    · calc
        _ = ∑j∈S,(1:ℝ) := sum_congr rfl (fun j hj=>by rw [if_pos (mem_filter.mp hj).2])
        _ = _ := by simp
    · calc
        _ = ∑j∈T,ρ := sum_congr rfl (fun j hj=>by rw [if_neg (mem_filter.mp hj).2])
        _ = _ := by simp [nsmul_eq_mul]
  rw [he]
  apply (div_le_iff₀ hH').mpr
  have hST' : (S.card:ℝ)+(T.card:ℝ)=(H:ℝ) := by exact_mod_cast hST
  have hb' : 2*(S.card:ℝ)≤(H:ℝ) := by exact_mod_cast hb
  nlinarith [mul_nonneg (show 0≤1-ρ by linarith) (show 0≤(H:ℝ)-2*(S.card:ℝ) by linarith),
    congrArg (fun z:ℝ=>z*ρ) hST']

end PTZ.R564R566
