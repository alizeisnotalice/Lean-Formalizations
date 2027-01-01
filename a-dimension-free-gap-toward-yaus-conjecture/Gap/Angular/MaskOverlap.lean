module

public import Gap.Angular.MaskScalars
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace YauGap

/-- Support of the cutoff along the integer labels, with the endpoints
retained. -/
noncomputable def maskIndices (j : ℕ) (u : ℝ) : Finset ℤ :=
  Finset.Icc (⌊u⌋ - 2 * (j : ℤ)) (⌊u⌋ + 2 * (j : ℤ))

theorem card_maskIndices (j : ℕ) (u : ℝ) : (maskIndices j u).card = 4*j + 1 := by
  rw [maskIndices, Int.card_Icc]
  omega

theorem mem_maskIndices_of_abs_le {j : ℕ} {u : ℝ} {l : ℤ} (h : |u - l| ≤ 2*j) :
    l ∈ maskIndices j u := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  rw [maskIndices, Finset.mem_Icc]
  constructor
  · have hb : (⌊u⌋ : ℝ) - 2*j ≤ l := by linarith [Int.floor_le u]
    exact_mod_cast hb
  · have hb : (l : ℝ) < (⌊u⌋ : ℝ) + 2*j + 1 := by linarith [Int.lt_floor_add_one u]
    have hb' : l < ⌊u⌋ + 2*(j : ℤ) + 1 := by exact_mod_cast hb
    omega

theorem cutoff_zero_outside_maskIndices {χ : ℝ → ℝ}
    (hsupport : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) {u : ℝ} {l : ℤ}
    (hl : l ∉ maskIndices j u) : χ ((u - l)/j) = 0 := by
  apply hsupport
  rw [abs_div, abs_of_nonneg (show 0 ≤ (j : ℝ) from Nat.cast_nonneg j), lt_div_iff₀ (by exact_mod_cast hj)]
  exact lt_of_not_ge fun h ↦ hl (mem_maskIndices_of_abs_le h)

/-- Only (O(j)) labels contribute when comparing two logarithmic amplitudes.
Their mean squared cutoff increments cost (O(1/j)). -/
theorem sum_cutoff_diff_sq_le {χ : ℝ → ℝ} {L : NNReal} (hL : LipschitzWith L χ)
    (hsupport : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j)
    (s : Finset ℤ) (u v : ℝ) :
    (∑ l ∈ s, (χ ((u - l)/j) - χ ((v - l)/j))^2) ≤
      (10 * (L : ℝ)^2 / j) * (u-v)^2 := by
  classical
  let active := maskIndices j u ∪ maskIndices j v
  let err := fun l : ℤ ↦ (χ ((u-l)/j) - χ ((v-l)/j))^2
  have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
  have hzero (l : ℤ) (hl : l ∉ active) : err l = 0 := by
    have hnot := not_or.mp (by simpa only [active, Finset.mem_union] using hl)
    simp [err, cutoff_zero_outside_maskIndices hsupport hj hnot.1,
      cutoff_zero_outside_maskIndices hsupport hj hnot.2]
  have hpoint (l : ℤ) : err l ≤ ((L : ℝ)^2 / (j : ℝ)^2) * (u-v)^2 := by
    have hdist := hL.dist_le_mul ((u-l)/j) ((v-l)/j)
    simp only [Real.dist_eq] at hdist
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_nonneg hjr.le] at hdist
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdist 2
    rw [sq_abs] at hs
    convert hs using 1
    rw [mul_pow, div_pow, sq_abs]
    ring
  have hcount : (active.card : ℝ) ≤ 10 * j := by
    have hc := Finset.card_union_le (maskIndices j u) (maskIndices j v)
    rw [card_maskIndices, card_maskIndices] at hc
    have hd : active.card ≤ 10 * j := by
      change (maskIndices j u ∪ maskIndices j v).card ≤ 10 * j
      omega
    exact_mod_cast hd
  have hs : s ∩ active ⊆ s := Finset.inter_subset_left
  have hsum : (∑ l ∈ s ∩ active, err l) = ∑ l ∈ s, err l := by
    apply Finset.sum_subset hs
    intro l hls hl
    exact hzero l (fun hla ↦ hl (Finset.mem_inter.mpr ⟨hls, hla⟩))
  rw [← hsum]
  calc
    _ ≤ ∑ _l ∈ s ∩ active, ((L : ℝ)^2 / (j : ℝ)^2) * (u-v)^2 :=
      Finset.sum_le_sum (fun l _ ↦ hpoint l)
    _ ≤ (active.card : ℝ) * (((L : ℝ)^2 / (j : ℝ)^2) * (u-v)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
        (by positivity)
    _ ≤ _ := by
      calc
        _ ≤ (10 * j) * (((L : ℝ)^2 / (j : ℝ)^2) * (u-v)^2) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
        _ = _ := by field_simp

end YauGap
