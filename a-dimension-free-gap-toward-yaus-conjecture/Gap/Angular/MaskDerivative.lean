module

public import Gap.Angular.MaskPairings

open Filter
open scoped Topology

@[expose] public section

namespace YauGap

/-- Chain rule at nonzero amplitudes for the logarithmic cutoff. -/
theorem cutoffMultiplier_deriv {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (j : ℕ) (l : ℤ) {a : ℝ} (ha : a ≠ 0) :
    deriv (cutoffMultiplier χ j l) a =
      deriv χ ((Real.logb 2 |a| - l) / j) * (a⁻¹ / Real.log 2 / j) := by
  have hscalar : HasDerivAt (fun x : ℝ ↦ (Real.logb 2 |x| - l) / j)
      (a⁻¹ / Real.log 2 / j) a := by
    simp only [Real.logb, Real.log_abs]
    exact (((Real.hasDerivAt_log ha).div_const (Real.log 2)).sub_const (l : ℝ)).div_const (j : ℝ)
  exact ((hχ _).hasDerivAt.comp a hscalar).deriv

theorem cutoff_deriv_zero_outside {χ : ℝ → ℝ} (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {u : ℝ} (hu : 2 < |u|) : deriv χ u = 0 := by
  have hev : ∀ᶠ x : ℝ in 𝓝 u, 2 < |x| := (continuous_abs.continuousAt (x := u)).eventually (eventually_gt_nhds hu)
  exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    (hev.mono fun x hx ↦ hsupport x hx)).deriv

/-- The squared derivative cost summed over an arbitrary finite collection of
dyadic masks, with the dimensionless scale (1/j). -/
theorem sum_cutoffMultiplier_weighted_deriv_sq_le
    {χ : ℝ → ℝ} {L : NNReal} (hχ : Differentiable ℝ χ)
    (hL : LipschitzWith L χ) (hsupport : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (s : Finset ℤ) {a : ℝ} (ha : a ≠ 0) :
    (∑ l ∈ s, (a * deriv (cutoffMultiplier χ j l) a)^2) ≤
      5 * (L : ℝ)^2 / (j * (Real.log 2)^2) := by
  classical
  let u := Real.logb 2 |a|
  let active := maskIndices j u
  let cost := fun l ↦ (a * deriv (cutoffMultiplier χ j l) a)^2
  have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hexact (l : ℤ) : cost l =
      (deriv χ ((u-l)/j))^2 / ((j : ℝ) * Real.log 2)^2 := by
    unfold cost
    rw [cutoffMultiplier_deriv hχ j l ha]
    field_simp
    rfl
  have hzero (l : ℤ) (hl : l ∉ active) : cost l = 0 := by
    rw [hexact]
    have harg : 2 < |(u-l)/j| := by
      rw [abs_div, abs_of_nonneg hjr.le, lt_div_iff₀ hjr]
      exact lt_of_not_ge fun h ↦ hl (mem_maskIndices_of_abs_le h)
    rw [cutoff_deriv_zero_outside hsupport harg, zero_pow (by decide), zero_div]
  have hsame : (∑ l ∈ s ∩ active, cost l) = ∑ l ∈ s, cost l := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro l hls hl
    exact hzero l (fun hla ↦ hl (Finset.mem_inter.mpr ⟨hls, hla⟩))
  have hcard : ((s ∩ active).card : ℝ) ≤ 5 * (j : ℝ) := by
    have hc : (s ∩ active).card ≤ active.card := Finset.card_le_card Finset.inter_subset_right
    have hcount : active.card = 4*j + 1 := card_maskIndices j _
    rw [hcount] at hc
    have h5 : (s ∩ active).card ≤ 5*j := by omega
    exact_mod_cast h5
  change (∑ l ∈ s, cost l) ≤ _
  rw [← hsame]
  calc
    _ ≤ ∑ _l ∈ s ∩ active, (L : ℝ)^2 / ((j : ℝ) * Real.log 2)^2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [hexact]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hb : |deriv χ ((u-l)/j)| ≤ L := norm_deriv_le_of_lipschitz hL
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ ≤ (5 * (j : ℝ)) * ((L : ℝ)^2 / ((j : ℝ) * Real.log 2)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

end YauGap
