module
public import R564R566.RadixBox
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

def radixGood {b : ℕ→ℕ} {P₀ L : ℕ} (H : ℕ→ℕ) (v : RadixBox b P₀ L) : Prop :=
  ∀ i : Fin L, H i ≤ (v.2 i).val ∧ (v.2 i).val+H i < b i

def shiftedBox {b : ℕ→ℕ} {P₀ L : ℕ} (H : ℕ→ℕ)
    (v : RadixBox b P₀ L) (hv : radixGood H v)
    (h : Fin L→ℤ) (hh : ∀ i,|h i|≤(H i:ℤ)) : RadixBox b P₀ L :=
  (v.1,fun i => ⟨((v.2 i).val+h i : ℤ).toNat,by
    have h0 : (0:ℤ)≤(v.2 i).val+h i := by
      have h1 := (abs_le.mp (hh i)).1
      have h2 := (hv i).1
      omega
    have h1 := (abs_le.mp (hh i)).2
    have h2 := (hv i).2
    omega⟩)

theorem shiftedBox_digit {b : ℕ→ℕ} {P₀ L : ℕ} (H : ℕ→ℕ)
    (v : RadixBox b P₀ L) (hv : radixGood H v)
    (h : Fin L→ℤ) (hh : ∀ i,|h i|≤(H i:ℤ)) (i : Fin L) :
    (((shiftedBox H v hv h hh).2 i).val : ℤ) = (v.2 i).val+h i := by
  unfold shiftedBox
  change ((Int.toNat ((v.2 i).val+h i:ℤ)):ℤ)=(v.2 i).val+h i
  apply Int.toNat_of_nonneg
  have h1 := (abs_le.mp (hh i)).1
  have h2 := (hv i).1
  omega

theorem radixBoxValue_eq_fin {b : ℕ→ℕ} {P₀ L : ℕ}
    (hb : ∀ i,0<b i) (v : RadixBox b P₀ L) :
    (radixBoxEncode hb v).val = v.1.val+∑ i:Fin L,radixPos b P₀ i * (v.2 i).val := by
  change v.1.val + (∑ i∈range L,radixPos b P₀ i*boxDigits v i) =
    v.1.val+∑ i:Fin L,radixPos b P₀ i*(v.2 i).val
  congr 1
  calc
    _ = ∑ i:Fin L,radixPos b P₀ i*boxDigits v i := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp [boxDigits,i.isLt]

theorem shiftedBox_value {b : ℕ→ℕ} {P₀ L : ℕ} (hb : ∀ i,0<b i)
    (H : ℕ→ℕ) (v : RadixBox b P₀ L) (hv : radixGood H v)
    (h : Fin L→ℤ) (hh : ∀ i,|h i|≤(H i:ℤ)) :
    ((radixBoxEncode hb (shiftedBox H v hv h hh)).val : ℤ) =
      (radixBoxEncode hb v).val+∑ i:Fin L,(radixPos b P₀ i:ℤ)*h i := by
  rw [radixBoxValue_eq_fin,radixBoxValue_eq_fin]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,shiftedBox]
  -- Expose actual integer values of shifted digits.
  change ((v.1.val:ℤ)+∑ i:Fin L,(radixPos b P₀ i:ℤ)*(((shiftedBox H v hv h hh).2 i).val:ℤ)) =
    (v.1.val:ℤ)+∑ i:Fin L,(radixPos b P₀ i:ℤ)*(v.2 i).val+∑ i:Fin L,(radixPos b P₀ i:ℤ)*h i
  simp_rw [shiftedBox_digit,mul_add,sum_add_distrib]
  ring

/-- If both circular coordinates have good digits, adding the actual signed integer
code changes precisely the corresponding digits, with no carry, borrow or top wrap. -/
theorem radix_no_carry {b : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀) (hb : ∀ i,0<b i)
    (H : ℕ→ℕ) (v : RadixBox b P₀ L) (hv : radixGood H v)
    (h : Fin L→ℤ) (hh : ∀ i,|h i|≤(H i:ℤ)) :
    letI : NeZero (radixPos b P₀ L) := ⟨(radixPos_pos hP hb L).ne'⟩
    ((radixBoxEncode hb (shiftedBox H v hv h hh)).val : ZMod (radixPos b P₀ L)) =
      ((radixBoxEncode hb v).val : ZMod (radixPos b P₀ L)) +
        ((∑ i:Fin L,(radixPos b P₀ i:ℤ)*h i : ℤ) : ZMod (radixPos b P₀ L)) := by
  letI : NeZero (radixPos b P₀ L) := ⟨(radixPos_pos hP hb L).ne'⟩
  have he := congrArg (fun z : ℤ => (z : ZMod (radixPos b P₀ L))) (shiftedBox_value hb H v hv h hh)
  simpa using he

end PTZ.R564R566
