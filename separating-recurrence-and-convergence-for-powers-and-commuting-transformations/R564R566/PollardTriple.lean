module
public import R564R566.PollardFinite
@[expose] public section
noncomputable section
open scoped BigOperators Pointwise
open Finset

namespace PTZ.R564R566
variable {p : ℕ} [Fact p.Prime]

def tripleCount (A B C : Finset (ZMod p)) : ℕ :=
  ∑ x : ZMod p, ∑ y : ZMod p, (countIndicator A x * countIndicator B y * countIndicator C (-x-y))

theorem tripleCount_swap12 (A B C : Finset (ZMod p)) :
    tripleCount A B C=tripleCount B A C := by
  unfold tripleCount
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rw [mul_comm (countIndicator A y) (countIndicator B x)]
  congr 2; abel

theorem tripleCount_swap23 (A B C : Finset (ZMod p)) :
    tripleCount A B C=tripleCount A C B := by
  unfold tripleCount
  apply sum_congr rfl
  intro x hx
  calc
    _ = ∑ y : ZMod p, (countIndicator A x * countIndicator B (-x-y) * countIndicator C (-x-(-x-y))) := by
      symm
      exact Equiv.sum_comp (countReflect (-x))
        (fun y=>countIndicator A x*countIndicator B y*countIndicator C (-x-y))
    _ = _ := by
      apply sum_congr rfl; intro y _
      rw [show (-x)-((-x)-y)=y by abel]
      ring

theorem tripleCount_pair (A B C : Finset (ZMod p)) :
    tripleCount A B C = ∑ z : ZMod p, (countIndicator C (-z)*pairCount A B z) := by
  unfold tripleCount pairCount
  simp_rw [mul_sum]
  calc
    _ = ∑ x : ZMod p, ∑ z : ZMod p, (countIndicator C (-z)* (countIndicator A x*countIndicator B (z-x))) := by
      apply sum_congr rfl
      intro x hx
      calc
        _ = ∑ z : ZMod p, (countIndicator A x * countIndicator B (z-x) * countIndicator C (-x-(z-x))) := by
          symm
          exact Equiv.sum_comp (Equiv.subRight x)
            (fun y=>countIndicator A x*countIndicator B y*countIndicator C (-x-y))
        _ = _ := by
          apply sum_congr rfl; intro z hz
          rw [show -x-(z-x)=-z by abel]
          ring
    _ = _ := sum_comm

theorem tripleCount_le_pair (A B C : Finset (ZMod p)) :
    tripleCount A B C ≤ A.card*B.card := by
  rw [tripleCount_pair,← pairCount_mass A B]
  apply sum_le_sum
  intro z hz
  unfold countIndicator; split_ifs <;> simp

theorem tripleCount_trunc (A B C : Finset (ZMod p)) (t : ℕ) :
    truncatedCount A B t + tripleCount A B C ≤ t*C.card+A.card*B.card := by
  rw [tripleCount_pair,←pairCount_mass A B]
  have hC : (∑ z : ZMod p,countIndicator C (-z))=C.card := by
    rw [←countIndicator_sum C]; exact Equiv.sum_comp (Equiv.neg _) (countIndicator C)
  rw [←hC,mul_sum,←sum_add_distrib]
  unfold truncatedCount
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  unfold countIndicator
  split_ifs <;> simp [min_le_left,min_le_right]

/-- Missing one ordinary triple sum forces the exact Cauchy–Davenport size budget. -/
theorem triple_size_bound (A B C : Finset (ZMod p)) (ξ : ZMod p)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hξ : ξ∉A+B+C) :
    A.card+B.card+C.card≤p+1 := by
  classical
  let D := C.image (fun c=>ξ-c)
  have hD : D.card=C.card := card_image_of_injective C (countReflect ξ).injective
  have hdis : Disjoint (A+B) D := by
    apply disjoint_left.mpr; intro z hz hD'
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hD'
    exact hξ (mem_add.mpr ⟨ξ-c,hz,c,hc,by abel⟩)
  have h1 := card_le_univ ((A+B)∪D)
  rw [card_union_of_disjoint hdis,hD,ZMod.card] at h1
  have h2 := ZMod.cauchy_davenport (Fact.out:Nat.Prime p) hA hB
  have h3 := card_pos.mpr hC
  omega

set_option maxHeartbeats 2000000 in
theorem triple_sorted_bound (A B C : Finset (ZMod p)) (ξ : ZMod p)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hab : A.card≤B.card) (hbc : B.card≤C.card) (hξ : ξ∉A+B+C) :
    12*tripleCount A B C≤(p+1)^2+3 := by
  classical
  let a := A.card
  let b := B.card
  let c := C.card
  let s := a+b+c
  let N := tripleCount A B C
  have hS : s≤p+1 := triple_size_bound A B C ξ hA hB hC hξ
  have ha : 0<a := card_pos.mpr hA
  have hb : 0<b := card_pos.mpr hB
  have hc : 0<c := card_pos.mpr hC
  have hAB : a≤b := hab
  have hBC : b≤c := hbc
  have hN : N≤a*b := tripleCount_le_pair A B C
  change 12*N≤(p+1)^2+3
  have hSS : s^2≤(p+1)^2 := Nat.pow_le_pow_left hS 2
  by_cases hBig : a+b≤c
  · have h1 : 4*a*b≤(a+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    have h2 : 2*(a+b)≤ s := by dsimp [s]; omega
    have h3 : (2*(a+b))^2≤ s^2 := Nat.pow_le_pow_left h2 2
    nlinarith
  · let D := a+b-c
    let t := D/2
    have hD : 0<D := by dsimp [D]; omega
    have ht : t≤a := by dsimp [t,D]; omega
    have hSum : a+b≤p := by dsimp [s] at hS; omega
    have htr : N+t*(a+b-t)≤t*c+a*b := by
      by_cases ht0 : t=0
      · simpa [ht0] using hN
      · have hpoll := pollard_actual A B t (by omega) ht hab hSum
        have htrunc := tripleCount_trunc A B C t
        dsimp [N,a,b,c] at *
        omega
    have htD : t≤D := by dsimp [t]; omega
    have htAB : t≤a+b := by omega
    have hDt : D+c=a+b := by dsimp [D]; omega
    have hDiv : D=2*t ∨ D=2*t+1 := by dsimp [t]; omega
    have hT : 4*t*(D-t)+1≥D^2 := by
      have hEq : D-t+t=D := by omega
      rcases hDiv with hv|hv <;> nlinarith
    have hprod : t*(a+b-t)=t*c+t*(D-t) := by
      have h1 : a+b-t+t=a+b := by omega
      have h2 : D-t+t=D := by omega
      nlinarith
    rw [hprod] at htr
    have hN' : N+t*(D-t)≤a*b := by omega
    -- Exact squared-distance identity, in integers to handle the difference D.
    have hcEq : (D:ℤ)=(a:ℤ)+b-c := by
      have hi : (D:ℤ)+c=a+b := by exact_mod_cast hDt
      linarith
    have hsEq : (s:ℤ)=a+b+c := by simp [s]
    have hquad : 12*(a:ℤ)*b-3*(D:ℤ)^2≤(s:ℤ)^2 := by
      rw [hcEq,hsEq]
      nlinarith [sq_nonneg ((a:ℤ)-b),sq_nonneg ((b:ℤ)-c),sq_nonneg ((a:ℤ)-c)]
    zify at hT hN' hSS ⊢
    nlinarith

theorem triple_finite_bound (A B C : Finset (ZMod p)) (ξ : ZMod p) (hξ : ξ∉A+B+C) :
    12*tripleCount A B C≤(p+1)^2+3 := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · by_cases hC : C.Nonempty
      · rcases le_total A.card B.card with hab|hba
        · rcases le_total B.card C.card with hbc|hcb
          · exact triple_sorted_bound A B C ξ hA hB hC hab hbc hξ
          · rcases le_total A.card C.card with hac|hca
            · rw [tripleCount_swap23 A B C]
              exact triple_sorted_bound A C B ξ hA hC hB hac hcb (by simpa [add_assoc,add_comm,add_left_comm] using hξ)
            · rw [tripleCount_swap23 A B C,tripleCount_swap12 A C B]
              exact triple_sorted_bound C A B ξ hC hA hB hca hab (by simpa [add_assoc,add_comm,add_left_comm] using hξ)
        · rcases le_total A.card C.card with hac|hca
          · rw [tripleCount_swap12 A B C]
            exact triple_sorted_bound B A C ξ hB hA hC hba hac (by simpa [add_assoc,add_comm,add_left_comm] using hξ)
          · rcases le_total B.card C.card with hbc|hcb
            · rw [tripleCount_swap12 A B C,tripleCount_swap23 B A C]
              exact triple_sorted_bound B C A ξ hB hC hA hbc hca (by simpa [add_assoc,add_comm,add_left_comm] using hξ)
            · rw [tripleCount_swap12 A B C,tripleCount_swap23 B A C,tripleCount_swap12 B C A]
              exact triple_sorted_bound C B A ξ hC hB hA hcb hba (by simpa [add_assoc,add_comm,add_left_comm] using hξ)
      · simp [not_nonempty_iff_eq_empty.mp hC,tripleCount,countIndicator]
    · simp [not_nonempty_iff_eq_empty.mp hB,tripleCount,countIndicator]
  · simp [not_nonempty_iff_eq_empty.mp hA,tripleCount,countIndicator]

end PTZ.R564R566
