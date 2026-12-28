module
public import R564R566.RadixInfinite
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

theorem radix_full_budget {b : ℕ→ℕ} (P₀ : ℕ) (hb : ∀ i,0<b i) (L : ℕ) :
    P₀ + ∑ i ∈ range L, radixPos b P₀ i*(b i-1) = radixPos b P₀ L := by
  induction L with
  | zero => simp [radixPos]
  | succ L ih =>
    rw [sum_range_succ,←add_assoc,ih,radixPos]
    have h : b L-1+1=b L := by have := hb L; omega
    calc
      _ = radixPos b P₀ L * (b L-1+1) := by ring
      _ = _ := by rw [h,mul_comm]

def radixFullValue (P : ℕ→ℕ) (L : ℕ) (r : ℕ) (x : ℕ→ℕ) : ℕ :=
  r + ∑ i ∈ range L, P i*x i

theorem radix_full_lt {b : ℕ→ℕ} {P₀ : ℕ} (hb : ∀ i,0<b i) (L : ℕ)
    {r : ℕ} (hr : r<P₀) {x : ℕ→ℕ} (hx : ∀ i<L,x i<b i) :
    radixFullValue (radixPos b P₀) L r x < radixPos b P₀ L := by
  have hs : (∑ i ∈ range L, radixPos b P₀ i*x i) ≤
      ∑ i ∈ range L, radixPos b P₀ i*(b i-1) := by
    apply sum_le_sum; intro i hi
    exact Nat.mul_le_mul_left _ (by have :=hx i (mem_range.mp hi); omega)
  unfold radixFullValue
  rw [←radix_full_budget P₀ hb L]
  omega

theorem radix_full_unique {b : ℕ→ℕ} {P₀ : ℕ} (hP : 0<P₀) (hb : ∀ i,0<b i)
    (L : ℕ) {r s : ℕ} (hr : r<P₀) (hs : s<P₀)
    {x y : ℕ→ℕ} (hx : ∀ i<L,x i<b i) (hy : ∀ i<L,y i<b i)
    (he : radixFullValue (radixPos b P₀) L r x = radixFullValue (radixPos b P₀) L s y) :
    r=s ∧ ∀ i<L,x i=y i := by
  induction L with
  | zero => simp [radixFullValue] at he ⊢; exact he
  | succ L ih =>
    have hx' : ∀ i<L,x i<b i := fun i hi=>hx i (by omega)
    have hy' : ∀ i<L,y i<b i := fun i hi=>hy i (by omega)
    have hA := radix_full_lt hb L hr hx'
    have hB := radix_full_lt hb L hs hy'
    let P := radixPos b P₀
    have hsplit : radixFullValue P L r x + P L*x L =
        radixFullValue P L s y + P L*y L := by
      simpa only [radixFullValue,sum_range_succ,add_assoc] using he
    have hEq := congrArg (fun z : ℕ => z%P L) hsplit
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hA,Nat.mod_eq_of_lt hB] at hEq
    have hh := ih hx' hy' hEq
    have hlast : x L=y L := by
      rw [hEq] at hsplit
      have hmul : P L*x L=P L*y L := Nat.add_left_cancel hsplit
      exact Nat.eq_of_mul_eq_mul_left (radixPos_pos hP hb L) hmul
    refine ⟨hh.1,?_⟩
    intro i hi; by_cases h : i=L
    · simpa [h] using hlast
    · exact hh.2 i (by omega)

/-- A literal uniform finite mixed-radix product with unused least residue. -/
abbrev RadixBox (b : ℕ→ℕ) (P₀ L : ℕ) := Fin P₀ × (∀ i : Fin L, Fin (b i))

def boxDigits {b : ℕ→ℕ} {P₀ L : ℕ} (v : RadixBox b P₀ L) (i : ℕ) : ℕ :=
  if hi : i<L then (v.2 ⟨i,hi⟩).val else 0

theorem boxDigits_lt {b : ℕ→ℕ} {P₀ L : ℕ} (v : RadixBox b P₀ L) :
    ∀ i<L,boxDigits v i<b i := by
  intro i hi; simp only [boxDigits,dif_pos hi]; exact (v.2 ⟨i,hi⟩).isLt

def radixBoxEncode {b : ℕ→ℕ} {P₀ L : ℕ} (hb : ∀ i,0<b i) (v : RadixBox b P₀ L) :
    Fin (radixPos b P₀ L) :=
  ⟨radixFullValue (radixPos b P₀) L v.1.val (boxDigits v),
    radix_full_lt hb L v.1.isLt (boxDigits_lt v)⟩

theorem radixBoxEncode_injective {b : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀) (hb : ∀ i,0<b i) :
    Function.Injective (radixBoxEncode (P₀:=P₀) (L:=L) hb) := by
  intro v w h
  have he := congrArg Fin.val h
  obtain ⟨hr,hx⟩ := radix_full_unique hP hb L v.1.isLt w.1.isLt (boxDigits_lt v) (boxDigits_lt w) he
  apply Prod.ext
  · exact Fin.ext hr
  · funext i; apply Fin.ext; simpa [boxDigits,i.isLt] using hx i.val i.isLt

theorem radixPos_prod (b : ℕ→ℕ) (P₀ L : ℕ) :
    radixPos b P₀ L = P₀ * ∏ i∈range L,b i := by
  induction L with
  | zero => simp [radixPos]
  | succ L ih => rw [radixPos,ih,prod_range_succ]; ring

theorem radixBox_card (b : ℕ→ℕ) (P₀ L : ℕ) :
    Fintype.card (RadixBox b P₀ L) = radixPos b P₀ L := by
  simp [RadixBox,Fintype.card_pi,radixPos_prod,Fin.prod_univ_eq_prod_range]

def radixBoxEquiv {b : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀) (hb : ∀ i,0<b i) :
    RadixBox b P₀ L ≃ Fin (radixPos b P₀ L) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨radixBoxEncode_injective hP hb,by rw [radixBox_card,Fintype.card_fin]⟩)

/-- True single-coordinate digit uniformity in a periodic grid. -/
theorem radixBox_filter_card {b : ℕ→ℕ} {P₀ L : ℕ} (i : Fin L) (A : Finset (Fin (b i))) :
    ((univ : Finset (RadixBox b P₀ L)).filter (fun v => v.2 i ∈ A)).card =
      P₀ * A.card * ∏ j∈(univ : Finset (Fin L)).erase i,b j := by
  classical
  let s : ∀ j : Fin L, Finset (Fin (b j)) := Function.update (fun j=>univ) i A
  have he : (univ : Finset (RadixBox b P₀ L)).filter (fun v=>v.2 i∈A) =
      (univ : Finset (Fin P₀)) ×ˢ Fintype.piFinset s := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_product,Fintype.mem_piFinset]
    constructor
    · intro hv j
      by_cases hij : j=i
      · subst j; simpa [s] using hv
      · simp [s,Function.update_of_ne hij]
    · intro hv; simpa [s] using hv i
  rw [he,card_product,Fintype.card_piFinset,card_univ,Fintype.card_fin, mul_assoc]
  congr 1
  rw [←mul_prod_erase (univ : Finset (Fin L)) (fun j=>(s j).card) (mem_univ i)]
  simp only [s,Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (mem_erase.mp hj).1]

end PTZ.R564R566
