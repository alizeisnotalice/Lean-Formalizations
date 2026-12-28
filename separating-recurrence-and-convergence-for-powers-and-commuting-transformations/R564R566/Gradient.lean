module
public import R564R566.Elementary
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566
variable {d : ℕ} {K : Type*} [CommRing K]

theorem elemGrad_eq (k : ℕ) (hk : 0<k) (x : Fin d→K) (i : Fin d) :
    elemGrad k x i = ∑ V ∈ ((univ : Finset (Fin d)).erase i).powersetCard (k-1), ∏ j ∈ V,x j := by
  classical
  unfold elemGrad
  rw [← sum_filter]
  refine sum_bij' (fun U _ => U.erase i) (fun V _ => insert i V) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    have hh := mem_filter.mp hU
    have hcard := (mem_powersetCard.mp hh.1).2
    exact mem_powersetCard.mpr ⟨by
      intro j hj; exact mem_erase.mpr ⟨(mem_erase.mp hj).1,(show j ∈ (univ : Finset (Fin d)) from mem_univ j)⟩,
      by rw [card_erase_of_mem hh.2,hcard]⟩
  · intro V hV
    have hh := mem_powersetCard.mp hV
    have hi : i ∉ V := fun h => (mem_erase.mp (hh.1 h)).1 rfl
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self _ _⟩
    rw [card_insert_of_notMem hi,hh.2]; omega
  · intro U hU; exact insert_erase (mem_filter.mp hU).2
  · intro V hV
    exact erase_insert (fun h => (mem_erase.mp ((mem_powersetCard.mp hV).1 h)).1 rfl)
  · intro U hU; rfl

theorem elemGrad_sum (k : ℕ) (hk : 0<k) (x : Fin d→K) :
    (∑ i, elemGrad k x i) = (d-(k-1) : ℕ) * elemSym (k-1) x := by
  classical
  simp_rw [elemGrad_eq k hk x]
  have he : ∀ i : Fin d, ((univ : Finset (Fin d)).erase i).powersetCard (k-1) =
      ((univ : Finset (Fin d)).powersetCard (k-1)).filter (i ∉ ·) := by
    intro i; ext V; simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨hV,hc⟩; exact ⟨⟨subset_univ _,hc⟩,fun hi=>(mem_erase.mp (hV hi)).1 rfl⟩
    · rintro ⟨⟨hV,hc⟩,hi⟩; exact ⟨fun j hj=>mem_erase.mpr ⟨fun h=>hi (h ▸ hj),mem_univ _⟩,hc⟩
  simp_rw [he,sum_filter,sum_comm (s:=univ)]
  unfold elemSym
  rw [mul_sum]
  apply sum_congr rfl
  intro V hV
  rw [← sum_filter]
  have he' : (univ.filter fun i : Fin d => i ∉ V) = univ \ V := by ext i; simp
  rw [he',sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ V),(mem_powersetCard.mp hV).2]
  simp

theorem elemSym_axis (k : ℕ) (x : Fin d→K) (i : Fin d) (t : K) :
    elemSym k (fun j => x j + if j=i then t else 0) = elemSym k x + t*elemGrad k x i := by
  classical
  unfold elemSym elemGrad
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  by_cases hi : i∈U
  · have h1 : (∏ j ∈ U, (x j + if j=i then t else 0)) =
      (x i+t)*(∏ j ∈ U.erase i, x j) := by
      rw [← mul_prod_erase U (fun j=>x j+if j=i then t else 0) hi,if_pos rfl]
      congr 1; apply prod_congr rfl
      intro j hj; simp [(mem_erase.mp hj).1]
    rw [h1,if_pos hi,←mul_prod_erase U x hi,add_mul]
  · simp only [if_neg hi,mul_zero,add_zero]
    apply prod_congr rfl
    intro j hj; have hji : j≠i := fun h=>hi (h ▸ hj)
    simp [hji]

theorem elemSym_axis_only (k : ℕ) (hk : 1<k) (i : Fin d) (t : K) :
    elemSym k (fun j => if j=i then t else 0) = 0 := by
  classical
  unfold elemSym
  apply sum_eq_zero
  intro U hU
  have hcard := (mem_powersetCard.mp hU).2
  have h : ∃ j∈U, j≠i := by
    by_contra hn
    have hsub : U ⊆ {i} := by intro j hj; simp; by_contra ht; exact hn ⟨j,hj,ht⟩
    have := card_le_card hsub
    simp only [card_singleton,hcard] at this
    omega
  obtain ⟨j,hj,hji⟩ := h
  exact prod_eq_zero hj (if_neg hji)

theorem elemSym_const (k : ℕ) (t : K) :
    elemSym (d:=d) k (fun _=>t) = (Nat.choose d k : K)*t^k := by
  classical
  unfold elemSym
  calc
    _ = ∑ U ∈ (univ : Finset (Fin d)).powersetCard k,t^k := by
      apply sum_congr rfl
      intro U hU; rw [prod_const,(mem_powersetCard.mp hU).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]; simp

end PTZ.R564R566
