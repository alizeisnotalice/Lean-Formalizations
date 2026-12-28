module
public import R564R566.RadixNoCarry
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

def badDigit (b H : ℕ) : Finset (Fin b) := by
  classical
  exact univ.filter fun i => i.val < H ∨ b ≤ i.val+H

theorem badDigit_card {b H : ℕ} (hH : H≤b) :
    (badDigit b H).card≤2*H := by
  classical
  let A : Finset (Fin b) := univ.filter fun i=>i.val<H
  let B : Finset (Fin b) := univ.filter fun i=>¬ i.val<b-H
  have hA : A.card=H := by simpa [A,min_eq_right hH] using (Fin.card_filter_val_lt (n:=b) (m:=H))
  have hB : B.card=H := by
    have h1 : (univ.filter fun i : Fin b => i.val<b-H).card=b-H := by
      rw [Fin.card_filter_val_lt,min_eq_right (Nat.sub_le _ _)]
    have h2 := card_filter_add_card_filter_not (s:=(univ : Finset (Fin b))) (p:=fun i=>i.val<b-H)
    rw [h1,card_univ,Fintype.card_fin] at h2
    change b-H+B.card=b at h2; omega
  have he : badDigit b H=A∪B := by
    ext i; simp only [badDigit,A,B,mem_filter,mem_univ,true_and,mem_union,not_lt]; omega
  rw [he]
  exact (card_union_le A B).trans (by rw [hA,hB]; omega)

def goodRadixSet {b : ℕ→ℕ} {P₀ L : ℕ} (H : ℕ→ℕ) : Finset (RadixBox b P₀ L) := by
  classical
  exact univ.filter (radixGood H)

theorem box_bad_coord_le {b H : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀)
    (hb : ∀ i,4*H i+1<b i) (i : Fin L) :
    ((univ : Finset (RadixBox b P₀ L)).filter (fun v=>v.2 i∈badDigit (b i) (H i))).card /
      (radixPos b P₀ L : ℝ) ≤ (2*H i:ℝ)/b i := by
  have hbpos : ∀ j,0<b j := fun j=>by have h:=hb j; omega
  have h := badDigit_card (b:=b i) (H:=H i) (by have hh:=hb i; omega)
  rw [radixBox_filter_card,radixPos_prod,←Fin.prod_univ_eq_prod_range,
    ←mul_prod_erase (univ : Finset (Fin L)) (fun j=>b j) (mem_univ i)]
  push_cast
  have hR : 0<(∏ j∈(univ : Finset (Fin L)).erase i,(b j:ℝ)) := prod_pos fun j _=>by exact_mod_cast hbpos j
  have hPr : 0<(P₀:ℝ) := by exact_mod_cast hP
  have hbr : 0<(b i:ℝ) := by exact_mod_cast hbpos i
  rw [div_le_div_iff₀ (by positivity) hbr]
  have hh : ((badDigit (b i) (H i)).card:ℝ)≤2*H i := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤(P₀:ℝ)*(b i:ℝ)*(∏ j∈(univ : Finset (Fin L)).erase i,(b j:ℝ)) by positivity)]

/-- Probability of a bad digit in one uniform coordinate is bounded by the
sum of the literal per-digit losses. -/
theorem radix_bad_mass {b H : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀) (hb : ∀ i,4*H i+1<b i) :
    1-((goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H).card : ℝ)/radixPos b P₀ L ≤
      ∑ i : Fin L,(2*H i:ℝ)/b i := by
  classical
  let Bad := (univ : Finset (RadixBox b P₀ L)).filter fun v=>¬radixGood H v
  have he : Bad = (univ : Finset (Fin L)).biUnion fun i=>
      (univ : Finset (RadixBox b P₀ L)).filter fun v=>v.2 i∈badDigit (b i) (H i) := by
    ext v
    constructor
    · intro hv
      have hb' : ¬radixGood H v := (mem_filter.mp hv).2
      change ¬∀ i:Fin L,H i≤(v.2 i).val ∧ (v.2 i).val+H i<b i at hb'
      push_neg at hb'
      obtain ⟨i,hi⟩ := hb'
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      unfold badDigit
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      have hbad := (mem_filter.mp (mem_filter.mp hi).2).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,fun hg=>by have hh:=hg i; omega⟩
  have hC := card_filter_add_card_filter_not (s:=(univ : Finset (RadixBox b P₀ L))) (p:=radixGood H)
  rw [card_univ] at hC
  change (goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H).card+Bad.card=Fintype.card (RadixBox b P₀ L) at hC
  rw [radixBox_card] at hC
  have hP' : 0<(radixPos b P₀ L:ℝ) := by exact_mod_cast radixPos_pos hP (fun j=>by have h:=hb j; omega) L
  have hCast : ((goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H).card:ℝ)+(Bad.card:ℝ)=radixPos b P₀ L := by exact_mod_cast hC
  have hCard : Bad.card ≤ ∑ i:Fin L, ((univ : Finset (RadixBox b P₀ L)).filter fun v=>v.2 i∈badDigit (b i) (H i)).card := by
    rw [he]; exact card_biUnion_le
  calc
    _ = (Bad.card:ℝ)/radixPos b P₀ L := by
      field_simp
      linarith
    _ ≤ (∑ i:Fin L, (((univ : Finset (RadixBox b P₀ L)).filter (fun v=>v.2 i∈badDigit (b i) (H i))).card:ℝ))/radixPos b P₀ L := by
      exact (div_le_div_iff_of_pos_right hP').mpr (by exact_mod_cast hCard)
    _ = ∑ i:Fin L, (((univ : Finset (RadixBox b P₀ L)).filter (fun v=>v.2 i∈badDigit (b i) (H i))).card:ℝ)/radixPos b P₀ L := by rw [sum_div]
    _ ≤ _ := sum_le_sum fun i _=>box_bad_coord_le hP hb i

/-- Two independent uniform coordinates have actual good-pair proportion at least
one minus the sum of the four boundary-digit losses. -/
theorem radix_good_pair_mass {b H : ℕ→ℕ} {P₀ L : ℕ} (hP : 0<P₀) (hb : ∀ i,4*H i+1<b i) :
    1-(∑ i : Fin L,(4*H i:ℝ)/b i) ≤
    (((goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H) ×ˢ
      (goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H)).card:ℝ)/(radixPos b P₀ L:ℝ)^2 := by
  have hs := radix_bad_mass (L:=L) hP hb
  rw [card_product,Nat.cast_mul,←pow_two,←div_pow]
  have he : (∑ i:Fin L,(4*H i:ℝ)/b i) = 2*(∑ i:Fin L,(2*H i:ℝ)/b i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; ring
  rw [he]
  nlinarith [sq_nonneg (1-((goodRadixSet (b:=b) (P₀:=P₀) (L:=L) H).card:ℝ)/radixPos b P₀ L)]

end PTZ.R564R566
