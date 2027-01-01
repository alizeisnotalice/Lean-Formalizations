module

public import Gap.Angular.MaskPairings
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

@[expose] public section

namespace YauGap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The predecessor of a bounded dyadic response in (5.3). -/
noncomputable def maskPredecessor (P : V →ₗ[ℝ] V) (z : V) (l : ℤ) : V :=
  (8 / amplitudeScale l) • P (P (P z))

/-- The same response written without differentiating the input, as in (5.3). -/
noncomputable def maskResponse (P : V →ₗ[ℝ] V) (z : V) (l : ℤ) : V :=
  (8 / amplitudeScale l) • (P (P z) - P (P (P z)))

theorem maskResponse_eq_X_predecessor (Xop P : V →ₗ[ℝ] V)
    (hXP : ∀ f, Xop (P f) = f - P f) (z : V) (l : ℤ) :
    Xop (maskPredecessor P z l) = maskResponse P z l := by
  simp [maskPredecessor, maskResponse, hXP]

theorem X_maskResponse (Xop P : V →ₗ[ℝ] V)
    (hXP : ∀ f, Xop (P f) = f - P f) (z : V) (l : ℤ) :
    Xop (maskResponse P z l) =
      (8 / amplitudeScale l) • (P z - (2 : ℝ) • P (P z) + P (P (P z))) := by
  simp only [maskResponse, map_smul, map_sub, hXP]
  congr 1
  module

theorem normalized_amplitudeMask_le
    {χ : ℝ → ℝ} (hsupport : ∀ u, 2 < |u| → χ u = 0) (hχ : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (l : ℤ) (a : ℝ) :
    |amplitudeMask χ j l a / amplitudeScale l| ≤ (2 : ℝ) ^ (2 * (j : ℝ)) := by
  by_cases ha : a = 0
  · subst a
    simp [amplitudeMask]; positivity
  let r := |a| / amplitudeScale l
  have hr : 0 < r := div_pos (abs_pos.mpr ha) (amplitudeScale_pos l)
  rw [amplitudeMask_formula ha, abs_div, abs_mul, abs_of_nonneg (amplitudeScale_pos l).le]
  change |a| * |χ (Real.logb 2 r / j)| / amplitudeScale l ≤ _
  by_cases harg : 2 < |Real.logb 2 r / j|
  · rw [hsupport _ harg, abs_zero, mul_zero, zero_div]
    positivity
  have hlog : Real.logb 2 r ≤ 2 * j := by
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
    exact (div_le_iff₀ hjr).1 ((le_abs_self _).trans (le_of_not_gt harg))
  have hrb := (Real.logb_le_iff_le_rpow (by norm_num) hr).1 hlog
  calc
    _ ≤ |a| * 1 / amplitudeScale l :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ _) (abs_nonneg _))
        (amplitudeScale_pos l).le
    _ ≤ _ := by simpa only [mul_one, r] using hrb

/-- The finite-list pointwise (ell^1) bound before applying the Markov
polynomial. The right hand side is independent of the amplitude and the list. -/
theorem sum_normalized_amplitudeMasks_le
    {χ : ℝ → ℝ} (hsupport : ∀ u, 2 < |u| → χ u = 0) (hχ : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (s : Finset ℤ) (a : ℝ) :
    (∑ l ∈ s, |amplitudeMask χ j l a / amplitudeScale l|) ≤
      (4 * (j : ℝ) + 1) * (2 : ℝ) ^ (2 * (j : ℝ)) := by
  classical
  let active := maskIndices j (Real.logb 2 |a|)
  let cost := fun l ↦ |amplitudeMask χ j l a / amplitudeScale l|
  have hzero (l : ℤ) (hl : l ∉ active) : cost l = 0 := by
    have hz := cutoff_zero_outside_maskIndices hsupport hj hl
    simp only [cost, amplitudeMask_eq_mul, cutoffMultiplier, hz, mul_zero, zero_div, abs_zero]
  have heq : (∑ l ∈ s ∩ active, cost l) = ∑ l ∈ s, cost l := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro l hls hl
    exact hzero l (fun hla ↦ hl (Finset.mem_inter.mpr ⟨hls, hla⟩))
  have hcard : ((s ∩ active).card : ℝ) ≤ 4 * (j : ℝ) + 1 := by
    have h : (s ∩ active).card ≤ active.card := Finset.card_le_card Finset.inter_subset_right
    have he : active.card = 4*j+1 := card_maskIndices j _
    rw [he] at h
    exact_mod_cast h
  change (∑ l ∈ s, cost l) ≤ _
  rw [← heq]
  calc
    _ ≤ ∑ _l ∈ s ∩ active, (2 : ℝ) ^ (2 * (j : ℝ)) :=
      Finset.sum_le_sum fun l _ ↦ normalized_amplitudeMask_le hsupport hχ hj l a
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- If the scalar resolvent and its complement contract a form seminorm,
then the dyadic response has the same budget after multiplying by its
amplitude scale. This applies to the defect seminorm in (5.3). -/
theorem maskResponse_scaled_budget
    (N : Seminorm ℝ V) (P : V →ₗ[ℝ] V)
    (hP : ∀ z, N (P z) ≤ N z) (hComp : ∀ z, N (z - P z) ≤ N z)
    (z : V) (l : ℤ) :
    N (amplitudeScale l • maskResponse P z l) ≤ 8 * N z := by
  have hcoeff : amplitudeScale l * (8 / amplitudeScale l) = 8 := by
    field_simp [(amplitudeScale_pos l).ne']
  rw [maskResponse, smul_smul, hcoeff, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    ((hComp (P (P z))).trans ((hP (P z)).trans (hP z))) (by norm_num)

end YauGap
