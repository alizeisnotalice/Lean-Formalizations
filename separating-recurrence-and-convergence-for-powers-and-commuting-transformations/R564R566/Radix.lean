module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

/-- Positive positional values, indexed starting at zero. -/
def radixPos (b : ℕ→ℕ) (P₀ : ℕ) : ℕ→ℕ
  | 0 => P₀
  | l+1 => b l * radixPos b P₀ l

theorem radixPos_pos {b : ℕ→ℕ} {P₀ : ℕ} (hP : 0<P₀) (hb : ∀ i,0<b i) (l : ℕ) :
    0<radixPos b P₀ l := by
  induction l with
  | zero => exact hP
  | succ l ih => exact Nat.mul_pos (hb l) ih

theorem radixPos_mono {b : ℕ→ℕ} {P₀ : ℕ} (hb : ∀ i,0<b i) :
    Monotone (radixPos b P₀) := by
  apply monotone_nat_of_le_succ
  intro i; rw [radixPos]
  exact Nat.le_mul_of_pos_left _ (hb i)

theorem radix_tail_budget {H b : ℕ→ℕ} {P₀ : ℕ} (hP : 0<P₀)
    (hb : ∀ i,4*H i+1 < b i) (l : ℕ) :
    4*(∑ i ∈ range l, H i * radixPos b P₀ i) + P₀ ≤ radixPos b P₀ l := by
  induction l with
  | zero => simp [radixPos]
  | succ l ih =>
    rw [sum_range_succ,radixPos]
    have h := Nat.mul_le_mul_right (radixPos b P₀ l) ((hb l).le)
    nlinarith

def radixEncodePrefix (P : ℕ→ℕ) (l : ℕ) (x : ℕ→ℤ) : ℤ :=
  ∑ i ∈ range l, (P i : ℤ)*x i

/-- Any finite signed digit difference is dominated by its highest differing digit. -/
theorem radix_highest_difference {H b : ℕ→ℕ} {P₀ : ℕ} (hP : 0<P₀)
    (hb : ∀ i,4*H i+1 < b i) (l : ℕ) (x y : ℕ→ℤ)
    (hx : ∀ i<l, |x i|≤(H i : ℤ)) (hy : ∀ i<l, |y i|≤(H i : ℤ))
    (hlt : y l < x l) :
    (radixPos b P₀ l : ℤ) < 2*(radixEncodePrefix (radixPos b P₀) (l+1) x-
        radixEncodePrefix (radixPos b P₀) (l+1) y) := by
  let P := radixPos b P₀
  have hcast : (4*(∑ i ∈ range l, H i * P i) + P₀ : ℕ) ≤ P l := radix_tail_budget hP hb l
  have hbound : 4*(∑ i ∈ range l, (H i : ℤ) * (P i : ℤ)) + (P₀ : ℤ) ≤ (P l : ℤ) := by exact_mod_cast hcast
  have hlow : -(2*(∑ i ∈ range l, (H i : ℤ)*(P i : ℤ))) ≤
      ∑ i ∈ range l, (P i : ℤ)*(x i-y i) := by
    rw [mul_sum,←sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    have hx' := (abs_le.mp (hx i (mem_range.mp hi))).1
    have hy' := (abs_le.mp (hy i (mem_range.mp hi))).2
    have hxy : -(2*(H i:ℤ))≤x i-y i := by linarith
    have := mul_le_mul_of_nonneg_left hxy (show (0:ℤ)≤P i by positivity)
    nlinarith
  have hhigh : (P l:ℤ)≤(P l:ℤ)*(x l-y l) := by
    have hh : (1:ℤ)≤x l-y l := by omega
    simpa using mul_le_mul_of_nonneg_left hh (show (0:ℤ)≤P l by positivity)
  unfold radixEncodePrefix
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  rw [sum_range_succ]
  change (P l:ℤ)<2*((∑ i ∈ range l, (P i:ℤ)*(x i-y i))+(P l:ℤ)*(x l-y l))
  nlinarith

/-- Actual finite-support integer map of the digit vector. -/
def radixEncode (P : ℕ→ℕ) (x : ℕ →₀ ℤ) : ℤ :=
  x.sum fun i n => (P i:ℤ)*n

theorem radixEncode_eq_prefix (P : ℕ→ℕ) (x : ℕ→₀ℤ) (l : ℕ)
    (h : ∀ i≥l, x i=0) : radixEncode P x = radixEncodePrefix P l x := by
  classical
  unfold radixEncode radixEncodePrefix Finsupp.sum
  apply sum_subset
  · intro i hi
    apply mem_range.mpr
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hi) (h i (by omega))
  · intro i hi hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

end PTZ.R564R566
