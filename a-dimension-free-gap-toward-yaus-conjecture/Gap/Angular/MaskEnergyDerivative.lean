module

public import Gap.Angular.ActualDyadicMarkovMass

open Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap

noncomputable def amplitudeMaskDerivativeError (χ : ℝ → ℝ) (j : ℕ) (S : Finset ℤ) (v : ℝ) : ℝ :=
  if v = 0 then 0 else ∑ l ∈ S, (v * deriv (cutoffMultiplier χ j l) v)^2

theorem amplitudeMaskAggregate_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) :
    ContDiff ℝ ∞ (amplitudeMaskAggregate χ j S) := by
  have hχ₂ : ContDiff ℝ ∞ (fun u ↦ (χ u)^2) := hχ.pow 2
  have hSupp₂ (u : ℝ) (hu : 2 < |u|) : (χ u)^2 = 0 := by rw [hsupp u hu]; norm_num
  rw [amplitudeMaskAggregate_as_sum]
  exact ContDiff.sum (s := S) (fun l _ ↦ amplitudeMask_smooth hχ₂ hSupp₂ hj l)

theorem sum_amplitudeMask_deriv_sq (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (v : ℝ) :
    (∑ l ∈ S, (deriv (amplitudeMask χ j l) v)^2) =
      deriv (amplitudeMaskAggregate χ j S) v + amplitudeMaskDerivativeError χ j S v := by
  let χ₂ := fun u ↦ (χ u)^2
  have hχ₂ : ContDiff ℝ ∞ χ₂ := hχ.pow 2
  have hSupp₂ (u : ℝ) (hu : 2 < |u|) : χ₂ u = 0 := by simp only [χ₂,hsupp u hu]; norm_num
  have hSmooth (l : ℤ) : ContDiff ℝ ∞ (amplitudeMask χ₂ j l) := amplitudeMask_smooth hχ₂ hSupp₂ hj l
  have hDeriv : deriv (amplitudeMaskAggregate χ j S) v =
      ∑ l ∈ S, deriv (amplitudeMask χ₂ j l) v := by
    rw [amplitudeMaskAggregate_as_sum]
    exact (HasDerivAt.fun_sum (u := S) (fun l _ ↦ ((hSmooth l).differentiable (by simp) v).hasDerivAt)).deriv
  rw [hDeriv]
  by_cases hv : v = 0
  · simp only [amplitudeMask_deriv hχ hsupp hj,amplitudeMask_deriv hχ₂ hSupp₂ hj,
      amplitudeMaskDerivativeError,hv,ite_true,zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero,zero_add]
  · simp only [amplitudeMask_deriv hχ hsupp hj,amplitudeMask_deriv hχ₂ hSupp₂ hj,
      amplitudeMaskDerivativeError,hv,ite_false,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have hC : cutoffMultiplier χ₂ j l = fun x ↦ (cutoffMultiplier χ j l x)^2 := rfl
    have hBase : HasDerivAt (cutoffMultiplier χ j l)
        (deriv χ ((Real.logb 2 |v| - l)/j) * (v⁻¹ / Real.log 2 / j)) v := by
      have q : HasDerivAt (fun x : ℝ ↦ (Real.logb 2 |x| - l) / j)
          (v⁻¹ / Real.log 2 / j) v := by
        simp only [Real.logb,Real.log_abs]
        exact (((Real.hasDerivAt_log hv).div_const _).sub_const _).div_const _
      exact ((hχ.differentiable (by simp) _).hasDerivAt.comp v q)
    have hSq : deriv (cutoffMultiplier χ₂ j l) v =
        2*cutoffMultiplier χ j l v*deriv (cutoffMultiplier χ j l) v := by
      rw [hC, hBase.deriv]
      change deriv (cutoffMultiplier χ j l ^ 2) v = _
      rw [(hBase.pow 2).deriv]
      ring
    rw [hSq,hC]
    ring

theorem amplitudeMaskDerivativeError_le {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (v : ℝ) :
    0 ≤ amplitudeMaskDerivativeError χ j S v ∧
    amplitudeMaskDerivativeError χ j S v ≤ 5*(L : ℝ)^2/(j*(Real.log 2)^2) := by
  unfold amplitudeMaskDerivativeError
  split
  · exact ⟨le_rfl,by positivity⟩
  · next hv =>
    exact ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _),
      sum_cutoffMultiplier_weighted_deriv_sq_le (hχ.differentiable (by simp)) hL hsupp hj S hv⟩

theorem sum_amplitudeMask_deriv_sq_bound {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (v : ℝ) :
    (∑ l ∈ S, (deriv (amplitudeMask χ j l) v)^2) ≤
      2 * (4*(j : ℝ)+1 + 5*(L : ℝ)^2/(j*(Real.log 2)^2)) := by
  by_cases hv : v = 0
  · simp only [amplitudeMask_deriv hχ hsupp hj,hv,ite_true,zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero]
    positivity
  have hD := (amplitudeMaskDerivativeError_le hχ hL hsupp hj S v).2
  unfold amplitudeMaskDerivativeError at hD
  rw [if_neg hv] at hD
  have hQ := cutoffMultiplier_sum_sq_le hsupp hc hj S v
  rw [show (∑ l ∈ S, deriv (amplitudeMask χ j l) v^2) =
    ∑ l ∈ S, (cutoffMultiplier χ j l v + v*deriv (cutoffMultiplier χ j l) v)^2 from by
      simp only [amplitudeMask_deriv hχ hsupp hj,hv,ite_false]]
  calc
    _ ≤ ∑ l ∈ S, 2 * ((cutoffMultiplier χ j l v)^2 + (v*deriv (cutoffMultiplier χ j l) v)^2) := by
      apply Finset.sum_le_sum
      intro l _
      nlinarith only [sq_nonneg (cutoffMultiplier χ j l v-v*deriv (cutoffMultiplier χ j l) v)]
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      linarith only [hD,hQ]

theorem amplitudeMaskAggregate_deriv_bound {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (v : ℝ) :
    |deriv (amplitudeMaskAggregate χ j S) v| ≤
      2 * (4*(j : ℝ)+1) + 3*(5*(L : ℝ)^2/(j*(Real.log 2)^2)) := by
  have hB := sum_amplitudeMask_deriv_sq_bound hχ hL hsupp hc hj S v
  have hE := sum_amplitudeMask_deriv_sq χ hχ hsupp hj S v
  obtain ⟨hD0,hD⟩ := amplitudeMaskDerivativeError_le hχ hL hsupp hj S v
  have hP : 0 ≤ ∑ l ∈ S, (deriv (amplitudeMask χ j l) v)^2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith only [hB,hE,hD0,hD,hP,
    (show (0 : ℝ) ≤ 4*(j : ℝ)+1 by positivity),
    (show (0 : ℝ) ≤ 5*(L : ℝ)^2/(j*(Real.log 2)^2) by positivity)]

end YauGap
