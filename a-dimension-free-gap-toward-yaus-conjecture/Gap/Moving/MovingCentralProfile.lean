module

public import Gap.Moving.ObstacleComparison

@[expose] public noncomputable section

open Set
open scoped ContDiff NNReal

namespace YauGap.Moving

/-- Smooth nonnegative profile on the original normalized primitive.
Squaring the two scalar transitions supplies the absorption bound. -/
def movingCentralProfile (a c d b : ℝ) (r : ℝ) : ℝ :=
  (Real.smoothTransition ((r-a)/(c-a))*Real.smoothTransition ((b-r)/(b-d)))^2

theorem movingCentralProfile_smooth (a c d b : ℝ) :
    ContDiff ℝ ∞ (movingCentralProfile a c d b) := by
  unfold movingCentralProfile
  have hL : ContDiff ℝ ∞ (fun r : ℝ => (r-a)/(c-a)) := (contDiff_id.sub contDiff_const).div_const _
  have hR : ContDiff ℝ ∞ (fun r : ℝ => (b-r)/(b-d)) := (contDiff_const.sub contDiff_id).div_const _
  exact ((Real.smoothTransition.contDiff.comp hL).mul (Real.smoothTransition.contDiff.comp hR)).pow 2

theorem movingCentralProfile_unit {a c d b r : ℝ} (ha : a < c) (hb : d < b)
    (hr : r ∈ Icc c d) : movingCentralProfile a c d b r = 1 := by
  unfold movingCentralProfile
  have hL : 1 ≤ (r-a)/(c-a) := (one_le_div (sub_pos.mpr ha)).mpr (sub_le_sub_right hr.1 a)
  have hR : 1 ≤ (b-r)/(b-d) := (one_le_div (sub_pos.mpr hb)).mpr (sub_le_sub_left hr.2 b)
  rw [Real.smoothTransition.one_of_one_le hL,Real.smoothTransition.one_of_one_le hR,mul_one,one_pow]

theorem movingCentralProfile_zero {a c d b r : ℝ} (ha : a < c) (hb : d < b)
    (hr : r ≤ a ∨ b ≤ r) : movingCentralProfile a c d b r = 0 := by
  unfold movingCentralProfile
  rcases hr with h|h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr ha.le)),zero_mul,zero_pow (by norm_num)]
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hb.le)),mul_zero,zero_pow (by norm_num)]

theorem movingCentralProfile_bounds (a c d b r : ℝ) : movingCentralProfile a c d b r ∈ Icc (0:ℝ) 1 := by
  unfold movingCentralProfile
  have h₁ := Real.smoothTransition.nonneg ((r-a)/(c-a))
  have h₂ := Real.smoothTransition.nonneg ((b-r)/(b-d))
  exact ⟨sq_nonneg _,pow_le_one₀ (mul_nonneg h₁ h₂)
    (mul_le_one₀ (Real.smoothTransition.le_one _) h₂ (Real.smoothTransition.le_one _))⟩

/-- The profile's derivative-square is bounded by the profile itself,
uniformly in all geometric data. -/
theorem movingCentralProfile_derivative_sq {a c d b r : ℝ} (ha : a < c) (hb : d < b)
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    (deriv (movingCentralProfile a c d b) r)^2 ≤
      (2*((D:ℝ)/(c-a)+(D:ℝ)/(b-d)))^2 * movingCentralProfile a c d b r := by
  let L := fun x : ℝ => (x-a)/(c-a)
  let R := fun x : ℝ => (b-x)/(b-d)
  let g := fun x => Real.smoothTransition (L x)*Real.smoothTransition (R x)
  have hLa : HasDerivAt L (1/(c-a)) r := by
    simpa only [L,id_eq,one_div] using ((hasDerivAt_id r).sub_const a).div_const (c-a)
  have hRa : HasDerivAt R (-1/(b-d)) r := by
    simpa only [R,id_eq,neg_div] using ((hasDerivAt_id r).const_sub b).div_const (b-d)
  have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hS (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hSmooth.differentiable (by simp) x).hasDerivAt
  have hL := (hS (L r)).comp r hLa
  have hR := (hS (R r)).comp r hRa
  have hg : HasDerivAt g
      ((deriv Real.smoothTransition (L r)*(1/(c-a)))*Real.smoothTransition (R r)+
        Real.smoothTransition (L r)*(deriv Real.smoothTransition (R r)*(-1/(b-d)))) r :=
    hL.mul hR
  have hL' : |deriv Real.smoothTransition (L r)*(1/(c-a))| ≤ (D:ℝ)/(c-a) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(c-a))]
    have hh : |deriv Real.smoothTransition (L r)| ≤ (D:ℝ) := by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := L r) hD
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(c-a))).trans_eq (by ring)
  have hR' : |deriv Real.smoothTransition (R r)*(-1/(b-d))| ≤ (D:ℝ)/(b-d) := by
    rw [abs_mul,show (-1:ℝ)/(b-d) = -(1/(b-d)) by ring,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/(b-d))]
    have hh : |deriv Real.smoothTransition (R r)| ≤ (D:ℝ) := by
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := R r) hD
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/(b-d))).trans_eq (by ring)
  have hg' : |deriv g r| ≤ (D:ℝ)/(c-a)+(D:ℝ)/(b-d) := by
    rw [hg.deriv]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hL'
    · rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hR'
  have hh := hg.differentiableAt.hasDerivAt.pow 2
  change HasDerivAt (movingCentralProfile a c d b) _ r at hh
  rw [hh.deriv]
  change (2*g r^1*deriv g r)^2 ≤ _ * (g r)^2
  rw [pow_one,show (2*g r*deriv g r)^2 = 4*(g r)^2*(deriv g r)^2 by ring]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hg' 2
  rw [sq_abs] at hSq
  exact (mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq (by ring)

end YauGap.Moving
