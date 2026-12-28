module
public import R564R566.RadixGoodMass
public import R564R566.RadixInfinite
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def blockOffset (m:ℕ→ℕ) (j:ℕ) : ℕ := ∑i∈range j,m i

theorem blockOffset_succ (m:ℕ→ℕ) (j:ℕ) : blockOffset m (j+1)=blockOffset m j+m j := sum_range_succ _ _

theorem blockOffset_mono (m:ℕ→ℕ) : Monotone (blockOffset m) := by
  apply monotone_nat_of_le_succ
  intro n; rw [blockOffset_succ]; omega

def blockIndex (m:ℕ→ℕ) (j:ℕ) (i:Fin (m j)) : ℕ := blockOffset m j+i.val

theorem blockIndex_lt_next (m:ℕ→ℕ) (j:ℕ) (i:Fin (m j)) : blockIndex m j i<blockOffset m (j+1) := by
  rw [blockIndex,blockOffset_succ]; omega

theorem blockIndex_lt (m:ℕ→ℕ) {j N:ℕ} (hj:j<N) (i:Fin (m j)) : blockIndex m j i<blockOffset m N :=
  (blockIndex_lt_next _ _ _).trans_le (blockOffset_mono _ (by omega))

theorem blockIndex_separated (m:ℕ→ℕ) {j k:ℕ} (h:j<k) (i:Fin (m j)) (l:Fin (m k)) : blockIndex m j i<blockIndex m k l := by
  have hh:=blockIndex_lt m h i
  change _<blockOffset m k+l.val
  omega

theorem blockIndex_inj (m:ℕ→ℕ) : Function.Injective (fun z:Σ j:ℕ,Fin (m j)=>blockIndex m z.1 z.2) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  change blockIndex m j i=blockIndex m k l at h
  have hj : j=k := by
    rcases lt_trichotomy j k with hlt|he|hgt
    · exact False.elim ((ne_of_lt (blockIndex_separated m hlt i l)) h)
    · exact he
    · exact False.elim ((ne_of_lt (blockIndex_separated m hgt l i)) h.symm)
  subst k
  have hi : i=l := by apply Fin.ext; unfold blockIndex at h; omega
  subst l; rfl

def blockSlot (m:ℕ→ℕ) (N:ℕ) (j:Fin N) (i:Fin (m j)) : Fin (blockOffset m N) :=
  ⟨blockIndex m j i,blockIndex_lt m j.isLt i⟩

theorem blockSlot_injective (m:ℕ→ℕ) (N:ℕ) : Function.Injective (fun z:Σ j:Fin N,Fin (m j)=>blockSlot m N z.1 z.2) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hh : blockIndex m j i=blockIndex m k l := congrArg Fin.val h
  have hS := blockIndex_inj m (a₁:=⟨j.val,i⟩) (a₂:=⟨k.val,l⟩) hh
  have hj : j=k := Fin.ext (congrArg Sigma.fst hS)
  subst k
  have hi : i=l := by apply Fin.ext; unfold blockIndex at hh; omega
  subst l; rfl

theorem blockSlot_card (m:ℕ→ℕ) (N:ℕ) : Fintype.card (Σj:Fin N,Fin (m j))=blockOffset m N := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range m N

def blockSlotEquiv (m:ℕ→ℕ) (N:ℕ) : (Σj:Fin N,Fin (m j)) ≃ Fin (blockOffset m N) :=
  Equiv.ofBijective (fun z=>blockSlot m N z.1 z.2) ⟨blockSlot_injective _ _,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨blockSlot_injective _ _,by rw [blockSlot_card,Fintype.card_fin]⟩ |>.2⟩

def blockFlatten (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) : ℕ→₀ℤ :=
  ∑j:Fin N,∑i:Fin (m j),Finsupp.single (blockIndex m j i) (h j i)

theorem blockFlatten_at (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) (j:ℕ) (i:Fin (m j)) :
    blockFlatten m N h (blockIndex m j i)= if j<N then h j i else 0 := by
  classical
  unfold blockFlatten
  simp_rw [Finset.sum_apply',Finsupp.single_apply]
  by_cases hj:j<N
  · rw [if_pos hj,Finset.sum_eq_single (⟨j,hj⟩:Fin N)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l hl hli
        have hne : blockIndex m j l≠blockIndex m j i := by
          intro he; apply hli; apply Fin.ext; unfold blockIndex at he; omega
        simp [hne,Ne.symm hne]
      · simp
    · intro k hk hkj
      apply sum_eq_zero; intro l hl
      have hne : blockIndex m k l≠blockIndex m j i := by
        intro he
        have hS:=blockIndex_inj m (a₁:=⟨k.val,l⟩) (a₂:=⟨j,i⟩) he
        exact hkj (Fin.ext (congrArg Sigma.fst hS))
      simp [hne,Ne.symm hne]
    · simp
  · rw [if_neg hj]
    apply sum_eq_zero; intro k hk
    apply sum_eq_zero; intro l hl
    have hne := ne_of_lt (blockIndex_separated m (show k.val<j by omega) l i)
    simp [hne,Ne.symm hne]

theorem blockFlatten_zero_above (m:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) (l:ℕ) (hl:blockOffset m N≤l) :
    blockFlatten m N h l=0 := by
  classical
  unfold blockFlatten
  simp_rw [Finset.sum_apply',Finsupp.single_apply]
  apply sum_eq_zero; intro j hj
  apply sum_eq_zero; intro i hi
  have hne : l≠blockIndex m j i := by have hh:=blockIndex_lt m j.isLt i; omega
  simp [hne,Ne.symm hne]

def blockLinearCode (m P:ℕ→ℕ) (j:ℕ) : (Fin (m j)→ℤ)→+ℤ where
  toFun h:=∑i,(P (blockIndex m j i):ℤ)*h i
  map_zero':=by simp
  map_add' x y:=by simp [mul_add,sum_add_distrib]

theorem blockFlatten_code (m P:ℕ→ℕ) (N:ℕ) (h:∀j,Fin (m j)→ℤ) :
    radixEncode P (blockFlatten m N h)=∑j:Fin N,blockLinearCode m P j (h j) := by
  change radixHom P (∑j:Fin N,∑i:Fin (m j),Finsupp.single (blockIndex m j i) (h j i))=_
  simp_rw [map_sum]
  apply sum_congr rfl; intro j hj
  apply sum_congr rfl; intro i hi
  change radixEncode P (Finsupp.single _ _) = _
  simp [radixEncode,blockLinearCode,Finsupp.sum_single_index]

end PTZ.R564R566
