module
public import R564R566.BlockEncoding
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

theorem radix_code_difference {H b:ℕ→ℕ} {P₀:ℕ} (hP:0<P₀) (hb:∀i,4*H i+1<b i)
    (x y:ℕ→₀ℤ) (hx:∀i,|x i|≤(H i:ℤ)) (hy:∀i,|y i|≤(H i:ℤ))
    (l:ℕ) (hlt:y l<x l) (hAbove:∀i>l,x i=y i) :
    (radixPos b P₀ l:ℤ)<2*(radixEncode (radixPos b P₀) x-radixEncode (radixPos b P₀) y) := by
  classical
  let M := max (x.support.sup id+1) (max (y.support.sup id+1) (l+1))
  have hxM : ∀i≥M,x i=0 := by
    intro i hi; apply Finsupp.notMem_support_iff.mp; intro h
    have h' := le_sup (f:=id) h; simp only [id_eq] at h'; dsimp [M] at hi; omega
  have hyM : ∀i≥M,y i=0 := by
    intro i hi; apply Finsupp.notMem_support_iff.mp; intro h
    have h' := le_sup (f:=id) h; simp only [id_eq] at h'; dsimp [M] at hi; omega
  rw [radixEncode_eq_prefix _ _ M hxM,radixEncode_eq_prefix _ _ M hyM]
  have hTrunc : radixEncodePrefix (radixPos b P₀) M x-radixEncodePrefix (radixPos b P₀) M y=
      radixEncodePrefix (radixPos b P₀) (l+1) x-radixEncodePrefix (radixPos b P₀) (l+1) y := by
    unfold radixEncodePrefix
    rw [←sum_sub_distrib,←sum_sub_distrib]
    apply Eq.symm; apply sum_subset (range_mono (by dsimp [M]; omega))
    intro i hi hn
    have h : l < i := by simp only [mem_range,not_lt] at hn; omega
    rw [hAbove i h,sub_self]
  rw [hTrunc]
  exact radix_highest_difference hP hb l x y (fun i _=>hx i) (fun i _=>hy i) hlt

theorem block_prefix_highest_order (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (b:ℕ→ℕ) (P₀:ℕ)
    (hP:0<P₀) (hb:∀i,4*universalDigitBound m S i+1<b i)
    (N M:ℕ) (h g:∀j,Fin (m j)→ℤ) (hh:allowedBlockPrefix m S N h) (hg:allowedBlockPrefix m S M g)
    (j:ℕ) (i:Fin (m j)) (hgt:g j i<h j i)
    (hAbove:∀k (l:Fin (m k)),blockIndex m j i<blockIndex m k l→h k l=g k l) :
    (radixPos b P₀ (blockIndex m j i):ℤ)<2*(blockPrefixCode m (radixPos b P₀) N h-blockPrefixCode m (radixPos b P₀) M g) := by
  let x:=blockFlatten m N h
  let y:=blockFlatten m M g
  rw [blockPrefixCode,←blockFlatten_code,blockPrefixCode,←blockFlatten_code]
  apply radix_code_difference hP hb x y (blockFlatten_bounded m S N h hh.1) (blockFlatten_bounded m S M g hg.1) (blockIndex m j i)
  · change blockFlatten m M g (blockIndex m j i)<blockFlatten m N h (blockIndex m j i)
    rw [blockFlatten_eq_zero_tail m N h hh.2,blockFlatten_eq_zero_tail m M g hg.2]
    exact hgt
  · intro ℓ hℓ
    by_cases he:ℓ<blockOffset m (max N M)
    · obtain ⟨⟨k,l⟩,heq⟩:=(blockSlotEquiv m (max N M)).surjective ⟨ℓ,he⟩
      have he' : blockIndex m k l=ℓ := congrArg Fin.val heq
      rw [←he'] at hℓ ⊢
      change blockFlatten m N h (blockIndex m k l)=blockFlatten m M g (blockIndex m k l)
      rw [blockFlatten_eq_zero_tail m N h hh.2,blockFlatten_eq_zero_tail m M g hg.2]
      exact hAbove k l hℓ
    · change blockFlatten m N h ℓ=blockFlatten m M g ℓ
      rw [blockFlatten_zero_above m N h ℓ ((blockOffset_mono m (le_max_left N M)).trans (le_of_not_gt he)),
        blockFlatten_zero_above m M g ℓ ((blockOffset_mono m (le_max_right N M)).trans (le_of_not_gt he))]

end PTZ.R564R566
