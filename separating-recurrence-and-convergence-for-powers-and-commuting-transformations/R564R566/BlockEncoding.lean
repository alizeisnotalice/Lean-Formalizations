module
public import R564R566.BlockCoordinates
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Set
namespace PTZ.R564R566

def blockDigitBound (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (j:ℕ) (i:Fin (m j)) : ℕ :=
  (S j).sup (fun v=>(v i).natAbs)

def universalDigitBound (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (l:ℕ) : ℕ := by
  classical
  exact if h:∃ z:Σj:ℕ,Fin (m j),blockIndex m z.1 z.2=l then
    max 1 (blockDigitBound m S h.choose.1 h.choose.2) else 1

theorem universalDigitBound_pos (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (l:ℕ) : 0<universalDigitBound m S l := by
  unfold universalDigitBound; split <;> omega

theorem universalDigitBound_at (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (j:ℕ) (i:Fin (m j)) :
    universalDigitBound m S (blockIndex m j i)=max 1 (blockDigitBound m S j i) := by
  classical
  unfold universalDigitBound
  split
  · rename_i h
    have he : h.choose=⟨j,i⟩ := blockIndex_inj m h.choose_spec
    rw [he]
  · rename_i h; exact False.elim (h ⟨⟨j,i⟩,rfl⟩)

theorem universalDigitBound_controls (m:ℕ→ℕ) (S:∀ j,Finset (Fin (m j)→ℤ)) (h:∀j,Fin (m j)→ℤ)
    (hh:∀j,h j∈S j) (j:ℕ) (i:Fin (m j)) : |h j i|≤(universalDigitBound m S (blockIndex m j i):ℤ) := by
  rw [universalDigitBound_at,←Int.natCast_natAbs]
  exact_mod_cast (le_sup (f:=fun v=>(v i).natAbs) (hh j)).trans (le_max_right 1 _)

theorem blockFlatten_bounded (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (N:ℕ) (h:∀j,Fin (m j)→ℤ)
    (hh:∀j,h j∈S j) (l:ℕ) : |blockFlatten m N h l|≤(universalDigitBound m S l:ℤ) := by
  classical
  by_cases hl:l<blockOffset m N
  · obtain ⟨⟨j,i⟩,he⟩:=(blockSlotEquiv m N).surjective ⟨l,hl⟩
    have he' : blockIndex m j i=l := congrArg Fin.val he
    rw [←he',blockFlatten_at,if_pos j.isLt]
    exact universalDigitBound_controls m S h hh j i
  · rw [blockFlatten_zero_above m N h l (Nat.le_of_not_gt hl),abs_zero]
    positivity

theorem blockFlatten_eq_zero_tail (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) (hh:∀j≥N,h j=0)
    (j:ℕ) (i:Fin (m j)) : blockFlatten m N h (blockIndex m j i)=h j i := by
  rw [blockFlatten_at]
  split
  · rfl
  · rename_i hnot; rw [hh j (Nat.le_of_not_gt hnot)]; rfl

def allowedBlockPrefix (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : Prop :=
  (∀j,h j∈S j) ∧ ∀j≥N,h j=0

def blockPrefixCode (m P:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : ℤ :=
  ∑j:Fin N,blockLinearCode m P j (h j)

theorem arbitrary_prefix_injective (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (b:ℕ→ℕ) (P₀:ℕ)
    (hp:0<P₀) (hb:∀ l,4*universalDigitBound m S l+1<b l)
    (N M:ℕ) (h h':∀j,Fin (m j)→ℤ) (hh:allowedBlockPrefix m S N h) (hh':allowedBlockPrefix m S M h')
    (he:blockPrefixCode m (radixPos b P₀) N h=blockPrefixCode m (radixPos b P₀) M h') : h=h' := by
  have hEq : blockFlatten m N h=blockFlatten m M h' := radix_injective hp hb
    (blockFlatten_bounded m S N h hh.1) (blockFlatten_bounded m S M h' hh'.1)
    (by rw [blockFlatten_code,blockFlatten_code]; exact he)
  funext j i
  have hc:=congrArg (fun v:ℕ→₀ℤ=>v (blockIndex m j i)) hEq
  rw [blockFlatten_eq_zero_tail m N h hh.2,blockFlatten_eq_zero_tail m M h' hh'.2] at hc
  exact hc

theorem blockPrefixCode_stable (m P:ℕ→ℕ) {N M:ℕ} (hNM:N≤M) (h:∀j,Fin (m j)→ℤ) (hN:∀j≥N,h j=0) :
    blockPrefixCode m P N h=blockPrefixCode m P M h := by
  unfold blockPrefixCode
  rw [Fin.sum_univ_eq_sum_range (fun j=>blockLinearCode m P j (h j)) N,Fin.sum_univ_eq_sum_range (fun j=>blockLinearCode m P j (h j)) M]
  exact sum_subset (range_mono hNM) (fun j hj hn=>by rw [hN j (by simpa using hn),map_zero])

theorem choose_block_encoding (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (F:ℕ→ℕ) {ε:ℝ} (hε:0<ε) :
    ∃ b:ℕ→ℕ,∃ P₀:ℕ,0<P₀ ∧ (∀i,4*universalDigitBound m S i+1<b i) ∧
      (∀i,F i<radixPos b P₀ i) ∧ (∀L,(∑i∈range L,(4*universalDigitBound m S i:ℝ)/b i)<ε) ∧
      (∀ N M:ℕ,∀h h':∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→allowedBlockPrefix m S M h'→
        blockPrefixCode m (radixPos b P₀) N h=blockPrefixCode m (radixPos b P₀) M h'→h=h') := by
  obtain ⟨b,P₀,hP,hb,hF,hBudget⟩:=choose_radices (universalDigitBound m S) F hε
  exact ⟨b,P₀,hP,hb,hF,hBudget,arbitrary_prefix_injective m S b P₀ hP hb⟩

end PTZ.R564R566
