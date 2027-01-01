module

public import Gap.Angular.MaskSmooth
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Filter Set
open scoped ContDiff Topology

@[expose] public section

namespace YauGap

theorem amplitudeMask_compactSupport {χ : ℝ → ℝ} (hsupp : ∀ x, 2 < |x| → χ x = 0)
    {j : ℕ} (hj : 0 < j) (l : ℤ) :
    HasCompactSupport (amplitudeMask χ j l) := by
  let R := (2 : ℝ)^((l : ℝ)+2*(j : ℝ))
  have hR : 0 < R := by dsimp [R]; positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro a ha
  by_contra hh
  have hr : R < |a| := by
    change ¬ (-R ≤ a ∧ a ≤ R) at hh
    rw [← abs_le] at hh
    exact lt_of_not_ge hh
  have ha0 : a ≠ 0 := abs_pos.mp (hR.trans hr)
  have hlog : (l : ℝ)+2*(j : ℝ) < Real.logb 2 |a| :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (abs_pos.mpr ha0)).mpr hr
  have hjr : 0 < (j : ℝ) := by exact_mod_cast hj
  have hgt : 2 < (Real.logb 2 |a|-(l : ℝ)) / (j : ℝ) := by
    rw [lt_div_iff₀ hjr]
    linarith only [hlog]
  have hz := hsupp _ (hgt.trans_le (le_abs_self _))
  exact ha (by rw [amplitudeMask_eq_mul,cutoffMultiplier,hz,mul_zero])

theorem amplitudeMask_lipschitz {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) :
    ∃ L : NNReal, LipschitzWith L (amplitudeMask χ j l) :=
  (amplitudeMask_smooth hχ hsupp hj l).lipschitzWith_of_hasCompactSupport
    (amplitudeMask_compactSupport hsupp hj l) (by simp)

noncomputable def amplitudeMaskAggregate (χ : ℝ → ℝ) (j : ℕ) (S : Finset ℤ) (v : ℝ) : ℝ :=
  v * ∑ l ∈ S, (cutoffMultiplier χ j l v)^2

theorem amplitudeMaskAggregate_as_sum (χ : ℝ → ℝ) (j : ℕ) (S : Finset ℤ) :
    amplitudeMaskAggregate χ j S = fun v ↦ ∑ l ∈ S, amplitudeMask (fun u ↦ (χ u)^2) j l v := by
  funext v
  simp only [amplitudeMaskAggregate,amplitudeMask_eq_mul,cutoffMultiplier,Finset.mul_sum]

theorem amplitudeMaskAggregate_lipschitz {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) :
    ∃ L : NNReal, LipschitzWith L (amplitudeMaskAggregate χ j S) := by
  classical
  let χ₂ := fun u ↦ (χ u)^2
  have hχ₂ : ContDiff ℝ ∞ χ₂ := hχ.pow 2
  have hs₂ : ∀ u, 2 < |u| → χ₂ u = 0 := by
    intro u hu
    simp only [χ₂,hsupp u hu,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  choose L hL using fun l ↦ amplitudeMask_lipschitz hχ₂ hs₂ hj l
  rw [amplitudeMaskAggregate_as_sum]
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨0,LipschitzWith.const (0 : ℝ)⟩
  | insert l S hl hS =>
    obtain ⟨M,hM⟩ := hS
    simp only [Finset.sum_insert hl]
    exact ⟨L l+M,(hL l).add hM⟩

theorem amplitudeMask_zero (χ : ℝ → ℝ) (j : ℕ) (l : ℤ) : amplitudeMask χ j l 0 = 0 := by
  simp [amplitudeMask]

theorem amplitudeMaskAggregate_zero (χ : ℝ → ℝ) (j : ℕ) (S : Finset ℤ) :
    amplitudeMaskAggregate χ j S 0 = 0 := by simp [amplitudeMaskAggregate]

end YauGap
