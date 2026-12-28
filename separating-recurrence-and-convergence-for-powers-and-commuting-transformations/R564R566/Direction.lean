module
public import R564R566.Gradient
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

theorem topChoose {p : ℕ} [Fact p.Prime] (hp : 2<p) :
    (Nat.choose (2*p-2) p : ZMod p)=1 := by
  have hk : 2*p-2 = p+(p-2) := by omega
  have hk' : p-2 < p := by omega
  have hmod : (2*p-2)%p = p-2 := by
    rw [hk,Nat.add_mod_left,Nat.mod_eq_of_lt hk']
  have hdiv : (2*p-2)/p = 1 := by
    rw [hk,add_comm p (p-2),Nat.add_div_right _ (by omega),Nat.div_eq_of_lt hk']
  have h : (Nat.choose (2*p-2) p : ZMod p) =
      (Nat.choose ((2*p-2)%p) (p%p) * Nat.choose ((2*p-2)/p) (p/p) : ℕ) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [h,hmod,hdiv,Nat.mod_self,Nat.div_self (by omega : 0<p),Nat.choose_zero_right,Nat.choose_self]
  norm_num

theorem middleChoose {p : ℕ} [Fact p.Prime] (hp : 2<p) {l : ℕ} (hl : 0<l) (hl' : l<p-1) :
    (Nat.choose (2*p-2-l) (p-l) : ZMod p)=0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact (Fact.out : Nat.Prime p).dvd_choose (by omega) (by omega) (by omega)

theorem diagonal_translation {p : ℕ} [Fact p.Prime] (hp : 2<p)
    (x : Fin (2*p-2)→ZMod p) (t : ZMod p) :
    elemSym p (fun i=> x i+t) = elemSym p x + (∑ i,elemGrad p x i)*t+t := by
  classical
  rw [elemSym_translate p x t,elemGrad_sum p (by omega) x]
  let f := fun l : ℕ => (Nat.choose (2*p-2-l) (p-l) : ZMod p) * elemSym l x * t^(p-l)
  change (∑ l ∈ range (p+1), f l) =
      elemSym p x + (((2*p-2-(p-1) : ℕ) : ZMod p)*elemSym (p-1) x)*t+t
  have hf : (∑ l ∈ range (p+1), f l) = ∑ l ∈ ({0,p-1,p}:Finset ℕ), f l := by
    symm
    apply sum_subset (by intro l hl; simp only [mem_insert,mem_singleton] at hl; rcases hl with (rfl|rfl|rfl); all_goals (simp <;> omega))
    intro l hl hnot
    have h0 : l≠0 := fun h=>hnot (by simp [h])
    have h1 : l≠p-1 := fun h=>hnot (by simp [h])
    have h2 : l≠p := fun h=>hnot (by simp [h])
    have hle := mem_range.mp hl
    simp [f,middleChoose hp (by omega : 0<l) (by omega : l<p-1)]
  have h01 : 0≠p-1 := by omega
  have h0p : 0≠p := by omega
  have h1p : p-1≠p := by omega
  rw [hf,sum_insert (by simp [h01,h0p]),sum_insert (by simp [h1p]),sum_singleton]
  have es0 : elemSym 0 x=1 := by simp [elemSym]
  have hsub : p-(p-1)=1 := by omega
  simp [f,es0,topChoose hp,ZMod.pow_card,hsub]
  ring

theorem direction_axis {p : ℕ} [Fact p.Prime] (hp : 2<p)
    (x : Fin (2*p-2)→ℤ) (t : ℤ) (i : Fin (2*p-2)) :
    let s := t • axis i
    labelQ p (x+s)-labelQ p x-∑ j,labelGrad p x j*(s j : ZMod p) = labelQ p s ∧
      labelQ p s=0 := by
  dsimp only
  classical
  have hs : ∀ j : Fin (2*p-2), ((t • axis i) j : ZMod p) = if j=i then (t:ZMod p) else 0 := by
    intro j; by_cases hj : j=i <;> simp [axis,hj,zsmul_eq_mul]
  have hQ : labelQ p (t • axis i)=0 := by
    unfold labelQ
    simp_rw [hs]
    exact elemSym_axis_only p (by omega) i (t:ZMod p)
  constructor
  · unfold labelQ labelGrad
    simp only [Pi.add_apply,Int.cast_add]
    simp_rw [hs]
    rw [elemSym_axis]
    have he : (∑ j : Fin (2*p-2), elemGrad p (fun j => (x j : ZMod p)) j *
        (if j=i then (t:ZMod p) else 0)) = elemGrad p (fun j => (x j : ZMod p)) i * (t:ZMod p) := by
      simp
    rw [he,elemSym_axis_only p (by omega)]
    ring
  · exact hQ

theorem direction_diag {p : ℕ} [Fact p.Prime] (hp : 2<p)
    (x : Fin (2*p-2)→ℤ) (t : ℤ) :
    let s := t • diagonal (2*p-2)
    labelQ p (x+s)-labelQ p x-∑ j,labelGrad p x j*(s j : ZMod p) = labelQ p s ∧
      labelQ p s=(t:ZMod p) := by
  dsimp only
  have hs : ∀ j : Fin (2*p-2), ((t • diagonal (2*p-2)) j : ZMod p) = (t:ZMod p) := by
    intro j; simp [diagonal,zsmul_eq_mul]
  have hQ : labelQ p (t • diagonal (2*p-2))=(t:ZMod p) := by
    unfold labelQ
    simp_rw [hs]
    rw [elemSym_const,topChoose hp,one_mul,ZMod.pow_card]
  constructor
  · rw [hQ]
    unfold labelQ labelGrad
    simp only [Pi.add_apply,Int.cast_add]
    simp_rw [hs]
    rw [diagonal_translation hp,←sum_mul]
    ring
  · exact hQ

theorem circle_increment_of_label {p : ℕ} [Fact p.Prime]
    {x y s : Fin (2*p-2)→ℤ}
    (h : labelQ p (x+s)-labelQ p x-∑ j,labelGrad p x j*(s j : ZMod p) = labelQ p s) :
    circularA p (x+s) y - circularA p x y + circularB p x (y+s) - circularB p x y =
      ZMod.toAddCircle (labelQ p s) := by
  unfold circularA circularB
  simp only [Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,map_add]
  rw [←h,map_sub,map_sub]
  abel

theorem complete_direction {p : ℕ} [Fact p.Prime] (hp : 2<p)
    (x : Fin (2*p-2)→ℤ) (t : ℤ) :
    (∀ i : Fin (2*p-2), let s := t • axis i;
       labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = 0) ∧
    (let s := t • diagonal (2*p-2);
      labelQ p (x+s)-labelQ p x-∑ j, labelGrad p x j * (s j : ZMod p) =
         labelQ p s ∧ labelQ p s = (t : ZMod p)) ∧
    (∀ (s y : Fin (2*p-2)→ℤ), (∃ i,s=t • axis i) ∨ s=t • diagonal (2*p-2) →
      circularA p (x+s) y - circularA p x y + circularB p x (y+s) - circularB p x y =
        ZMod.toAddCircle (labelQ p s)) := by
  refine ⟨direction_axis hp x t,direction_diag hp x t,?_⟩
  intro s y h
  rcases h with ⟨i,rfl⟩|rfl
  · exact circle_increment_of_label (direction_axis hp x t i).1
  · exact circle_increment_of_label (direction_diag hp x t).1

end PTZ.R564R566
