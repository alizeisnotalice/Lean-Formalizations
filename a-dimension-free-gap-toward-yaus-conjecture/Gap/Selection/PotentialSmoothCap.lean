module

public import Gap.Selection.PotentialHeatReplacement
public import Gap.Selection.PotentialLimit

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

def smoothSquareCap (L x : ℝ) := x^2*(1-amplitudeCutoff (2*L) x)

def smoothSquarePrimitive (L x : ℝ) := ∫ t : ℝ in 0..x, smoothSquareCap L t

def averageSmoothSquareCap (L x : ℝ) := ∫ t : ℝ in 0..1, smoothSquareCap L (t*x)

theorem smoothSquareCap_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothSquareCap L) :=
  (contDiff_id.pow 2).mul (contDiff_const.sub (amplitudeCutoff_smooth (2*L)))

theorem smoothSquarePrimitive_hasDerivAt (L x : ℝ) :
    HasDerivAt (smoothSquarePrimitive L) (smoothSquareCap L x) x := by
  have hc := (smoothSquareCap_smooth L).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem smoothSquarePrimitive_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothSquarePrimitive L) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (smoothSquarePrimitive_hasDerivAt L x).differentiableAt,?_⟩
  rw [funext fun x => (smoothSquarePrimitive_hasDerivAt L x).deriv]
  exact smoothSquareCap_smooth L

theorem smoothSquarePrimitive_eq (L x : ℝ) :
    smoothSquarePrimitive L x = x*averageSmoothSquareCap L x := by
  by_cases h : x = 0
  · simp [h,smoothSquarePrimitive]
  unfold smoothSquarePrimitive averageSmoothSquareCap
  rw [intervalIntegral.integral_comp_mul_right (smoothSquareCap L) h,zero_mul,one_mul,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem smoothSquareCap_eq {L x : ℝ} (hL : 0 < L) (hx : |x| ≤ L) :
    smoothSquareCap L x = x^2 := by
  have h : |x| ≤ (2*L)/2 := by linarith only [hx]
  rw [smoothSquareCap,amplitudeCutoff_eq_zero (by positivity) h,sub_zero,mul_one]

theorem smoothSquareCap_large {L x : ℝ} (hL : 0 < L) (hx : 2*L ≤ |x|) :
    smoothSquareCap L x = 0 := by
  rw [smoothSquareCap,amplitudeCutoff_eq_one (by positivity) hx,sub_self,mul_zero]

theorem smoothSquareCap_bounds {L : ℝ} (hL : 0 < L) (x : ℝ) :
    0 ≤ smoothSquareCap L x ∧ smoothSquareCap L x ≤ 4*L^2 := by
  by_cases hx : 2*L ≤ |x|
  · rw [smoothSquareCap_large hL hx]
    exact ⟨le_rfl,by positivity⟩
  have hB := amplitudeCutoff_range (show 0 < 2*L by positivity) x
  have hh : x^2 ≤ (2*L)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hx) 2
  refine ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hB.2),?_⟩
  calc
    smoothSquareCap L x ≤ x^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hB.1])
    _ ≤ _ := by nlinarith only [hh]

theorem smoothSquareCap_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L > 0, ∀ x, |deriv (smoothSquareCap L) x| ≤ B*L := by
  obtain ⟨C,hC,hC'⟩ := amplitudeCutoff_deriv_bound
  refine ⟨4+2*C,by positivity,?_⟩
  intro L hL x
  have hD₁ := hasDerivAt_pow 2 x
  have hD₂ := ((amplitudeCutoff_smooth (2*L)).differentiable (by simp) x).hasDerivAt
  have h := (hD₁.mul (hD₂.const_sub (1:ℝ))).deriv
  norm_num at h
  change deriv (smoothSquareCap L) x = _ at h
  rw [h]
  by_cases hx : 2*L ≤ |x|
  · rw [amplitudeCutoff_eq_one (by positivity) hx,amplitudeCutoff_deriv_zero (by positivity) (Or.inr hx)]
    simp only [sub_self,mul_zero,neg_zero,add_zero,abs_zero]
    positivity
  · push_neg at hx
    have hB := amplitudeCutoff_range (show 0 < 2*L by positivity) x
    have hCp := hC' (2*L) (by positivity) x
    have hh : x^2 ≤ (2*L)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    have hOne : |1-amplitudeCutoff (2*L) x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hB.2)]
      linarith only [hB.1]
    calc
      _ ≤ |2*x*(1-amplitudeCutoff (2*L) x)|+|-(x^2*deriv (amplitudeCutoff (2*L)) x)| :=
        abs_add_le _ _
      _ ≤ (4*L)+(2*L)^2*(C/(2*L)) := by
        simp only [abs_neg, abs_mul,show |(2:ℝ)| = 2 by norm_num,
          abs_of_nonneg (sq_nonneg x)]
        apply add_le_add
        · exact (mul_le_of_le_one_right (by positivity) hOne).trans (by linarith only [hx])
        · exact mul_le_mul hh hCp (abs_nonneg _) (by positivity)
      _ = (4+2*C)*L := by field_simp [hL.ne']

theorem averageSmoothSquareCap_eq {L x : ℝ} (hL : 0 < L) (hx : |x| ≤ L) :
    averageSmoothSquareCap L x = x^2/3 := by
  unfold averageSmoothSquareCap
  calc
    _ = ∫ t : ℝ in 0..1, t^2*x^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change smoothSquareCap L (t*x) = t^2*x^2
      rw [smoothSquareCap_eq hL, mul_pow]
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx
    _ = _ := by rw [intervalIntegral.integral_mul_const,integral_pow]; norm_num; ring

theorem averageSmoothSquareCap_bounds {L : ℝ} (hL : 0 < L) (x : ℝ) :
    0 ≤ averageSmoothSquareCap L x ∧ averageSmoothSquareCap L x ≤ 4*L^2 := by
  have hc := (smoothSquareCap_smooth L).continuous.comp (continuous_id.mul_const x)
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => (smoothSquareCap_bounds hL (t*x)).1)
  · calc
      _ ≤ ∫ _ : ℝ in 0..1, 4*L^2 := intervalIntegral.integral_mono_on zero_le_one
        (hc.intervalIntegrable 0 1) intervalIntegrable_const
        (fun t _ => (smoothSquareCap_bounds hL (t*x)).2)
      _ = _ := by simp

theorem averageSmoothSquareCap_continuous {L : ℝ} (hL : 0 < L) :
    Continuous (averageSmoothSquareCap L) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply ((continuous_id.pow 2).div_const (3:ℝ)).continuousAt.congr
    have hE := continuous_abs.continuousAt.eventually_lt continuousAt_const
      (show |(0:ℝ)| < L by simpa only [abs_zero] using hL)
    exact hE.mono fun y hy => (averageSmoothSquareCap_eq hL hy.le).symm
  · apply ((smoothSquarePrimitive_smooth L).continuous.continuousAt.div continuous_id.continuousAt hx).congr
    exact (eventually_ne_nhds hx).mono fun y hy => by
      change smoothSquarePrimitive L y / y = averageSmoothSquareCap L y
      rw [smoothSquarePrimitive_eq,div_eq_iff hy]
      ring

theorem smooth_cap_one_le_amplitude_tail {L x : ℝ} (hL : 1 ≤ L) :
    squareCap 1 x ≤ 3*(smoothSquareCap L x-2*averageSmoothSquareCap L x) +
      if L < |x| then 25*L^2 else 0 := by
  have hP : 0 < L := zero_lt_one.trans_le hL
  by_cases hx : |x| ≤ L
  · rw [if_neg (not_lt_of_ge hx),add_zero,smoothSquareCap_eq hP hx,averageSmoothSquareCap_eq hP hx]
    have h := min_le_left (x^2) ((1:ℝ)^2)
    unfold squareCap
    exact h.trans_eq (by ring)
  · rw [if_pos (lt_of_not_ge hx)]
    have hB := smoothSquareCap_bounds hP x
    have hC := averageSmoothSquareCap_bounds hP x
    have h := min_le_right (x^2) ((1:ℝ)^2)
    have hL2 : (1:ℝ)^2 ≤ L^2 := pow_le_pow_left₀ zero_le_one hL 2
    unfold squareCap
    linarith only [h,hB.1,hC.2,hL2]

end YauGap.Selection
