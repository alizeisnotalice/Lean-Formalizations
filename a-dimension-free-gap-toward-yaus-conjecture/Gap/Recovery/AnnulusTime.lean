module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

def annulusTimeWeight (l t : ℝ) : ℝ :=
  Real.smoothTransition ((t-l/4)/(l/4)) * Real.smoothTransition ((2*l-t)/l)

theorem annulusTimeWeight_smooth (l : ℝ) : ContDiff ℝ ∞ (annulusTimeWeight l) := by
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem annulusTimeWeight_bound (l t : ℝ) : 0 ≤ annulusTimeWeight l t ∧ annulusTimeWeight l t ≤ 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  unfold annulusTimeWeight
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by simpa only [one_mul] using Real.smoothTransition.le_one _)

theorem annulusTimeWeight_one {l t : ℝ} (hl : 0 < l) (ht : t ∈ Icc (l/2) l) :
    annulusTimeWeight l t = 1 := by
  have h₁ : 1 ≤ (t-l/4)/(l/4) := (le_div_iff₀ (by positivity)).mpr (by linarith [ht.1])
  have h₂ : 1 ≤ (2*l-t)/l := (le_div_iff₀ hl).mpr (by linarith [ht.2])
  rw [annulusTimeWeight, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

theorem annulusTimeWeight_left {l : ℝ} : annulusTimeWeight l (l/4) = 0 := by
  simp [annulusTimeWeight]

theorem annulusTimeWeight_right {l : ℝ} : annulusTimeWeight l (2*l) = 0 := by
  simp [annulusTimeWeight]

theorem smoothTransition_derivative_bounded : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv_one
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hd.continuousOn
  let C := max C₀ 0
  refine ⟨C, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [← Real.norm_eq_abs]
    exact (hC₀ t ht).trans (le_max_left _ _)
  by_cases ht₀ : t < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (show ∀ᶠ x : ℝ in 𝓝 t, x ∈ Iio 0 from Iio_mem_nhds ht₀).mono
        fun x hx => Real.smoothTransition.zero_of_nonpos hx.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · have ht₁ : 1 < t := by
      have ht' : 0 ≤ t := not_lt.mp ht₀
      by_contra! hn
      exact ht ⟨ht',hn⟩
    have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (show ∀ᶠ x : ℝ in 𝓝 t, x ∈ Ioi 1 from Ioi_mem_nhds ht₁).mono
        fun x hx => Real.smoothTransition.one_of_one_le hx.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

/-- The time cutoff for the annulus is uniform in the scale. -/
theorem annulusTimeWeight_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ l > 0, ∀ t,
    |deriv (annulusTimeWeight l) t| ≤ C/l := by
  obtain ⟨C,hC,hD⟩ := smoothTransition_derivative_bounded
  refine ⟨5*C, by positivity, fun l hl t => ?_⟩
  let u (r : ℝ) := (r-l/4)/(l/4)
  let v (r : ℝ) := (2*l-r)/l
  let S := Real.smoothTransition
  have hS : Differentiable ℝ S := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hu : HasDerivAt u (1/(l/4)) t := by
    simpa [u] using ((hasDerivAt_id t).sub_const (l/4)).div_const (l/4)
  have hv : HasDerivAt v (-1/l) t := by
    simpa [v] using ((hasDerivAt_const t (2*l)).sub (hasDerivAt_id t)).div_const l
  have hdu := (hS (u t)).hasDerivAt.comp t hu
  have hdv := (hS (v t)).hasDerivAt.comp t hv
  change |deriv (fun r => S (u r) * S (v r)) t| ≤ _
  have hEq := (hdu.mul hdv).deriv
  change deriv (fun r => S (u r) * S (v r)) t = _ at hEq
  rw [hEq]
  have hS₁ : |S (u t)| ≤ 1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hS₂ : |S (v t)| ≤ 1 := by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hP : 0 ≤ 1 / (l/4) := by positivity
  have hQ : (-1 : ℝ) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hl.le
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_of_nonneg hP, abs_of_nonpos hQ]
  calc
    _ ≤ C * (1 / (l / 4)) * 1 + 1 * (C * -(-1 / l)) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right (hD (u t)) hP) hS₂
          (abs_nonneg _) (mul_nonneg hC hP))
        (mul_le_mul hS₁ (mul_le_mul_of_nonneg_right (hD (v t)) (neg_nonneg.mpr hQ))
          (mul_nonneg (abs_nonneg _) (neg_nonneg.mpr hQ)) zero_le_one)
    _ = _ := by
      field_simp
      ring

/-- Integration by parts of the cutoff normal-score inequality. The heat
term uses only its integrated mass, and the divergence error is kept
as the signed annular integral. -/
theorem annulus_cutoff_score_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℝ), 0 < l → ∀ (N H HD R : ℝ → ℝ),
      (∀ t ∈ Icc 0 (2*l), 0 ≤ H t) →
      (∀ t ∈ Icc (l/4) (2*l), 0 ≤ N t) →
      (∀ t ∈ Icc (l/4) (2*l), N t ≤ HD t + H t/(2*t) - R t) →
      (∀ t ∈ Icc (l/4) (2*l), HasDerivAt H (HD t) t) →
      IntervalIntegrable N volume (l/4) (2*l) →
      IntervalIntegrable H volume 0 (2*l) →
      IntervalIntegrable HD volume (l/4) (2*l) →
      IntervalIntegrable R volume (l/4) (2*l) →
      (∫ t in l/2..l, N t) ≤ C/l * (∫ t in 0..2*l, H t) +
        |∫ t in l/4..2*l, annulusTimeWeight l t * R t| := by
  obtain ⟨D,hD,hD'⟩ := annulusTimeWeight_derivative_bound
  refine ⟨D+2, by positivity, fun l hl N H HD R hH hN hIneq hDer hNI hHI hDI hRI => ?_⟩
  let a := l/4
  let b := 2*l
  let w := annulusTimeWeight l
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have ha₁ : a ≤ l/2 := by dsimp [a]; linarith
  have h₁b : l ≤ b := by dsimp [b]; linarith
  have hwc := (annulusTimeWeight_smooth l).continuous
  have hwD : Continuous (deriv w) := (annulusTimeWeight_smooth l).continuous_deriv (by simp)
  have hHw : IntervalIntegrable H volume a b := hHI.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left ha.le)
  have hNIw : IntervalIntegrable (fun t => w t * N t) volume a b := hNI.continuousOn_mul hwc.continuousOn
  have hFirst : (∫ t in l/2..l, N t) ≤ ∫ t in a..b, w t * N t := by
    rw [intervalIntegral.integral_of_le (by linarith : l/2 ≤ l), intervalIntegral.integral_of_le hab]
    have he : (∫ t in Ioc (l/2) l, N t) = ∫ t in Ioc (l/2) l, w t * N t := by
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        change N t = w t * N t
        rw [show w t = 1 from annulusTimeWeight_one hl ⟨ht.1.le,ht.2⟩, one_mul]
    rw [he]
    exact setIntegral_mono_set hNIw.1 ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht => mul_nonneg (annulusTimeWeight_bound l t).1 (hN t ⟨ht.1.le,ht.2⟩))
      (Eventually.of_forall fun t ht => ⟨ha₁.trans_lt ht.1, ht.2.trans h₁b⟩)
  have hDInt : IntervalIntegrable (fun t => w t * HD t) volume a b := hDI.continuousOn_mul hwc.continuousOn
  have hHR : ContinuousOn (fun t : ℝ => w t / (2*t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hwc.continuousOn.div ((continuous_const.mul continuous_id).continuousOn)
      (fun t ht => mul_ne_zero two_ne_zero (ha.trans_le ht.1).ne')
  have hHDiv : IntervalIntegrable (fun t => (w t / (2*t)) * H t) volume a b :=
    hHw.continuousOn_mul hHR
  have hRInt : IntervalIntegrable (fun t => w t * R t) volume a b := hRI.continuousOn_mul hwc.continuousOn
  have hComp :
      (∫ t in a..b, w t * N t) ≤
      (∫ t in a..b, w t * HD t) + (∫ t in a..b, (w t/(2*t)) * H t) -
      ∫ t in a..b, w t * R t := by
    have h' : (∫ t in a..b, w t * N t) ≤
        ∫ t in a..b, (w t * HD t + (w t/(2*t)) * H t) - w t * R t := by
      apply intervalIntegral.integral_mono_on hab hNIw ((hDInt.add hHDiv).sub hRInt)
      intro t ht
      have h := mul_le_mul_of_nonneg_left (hIneq t ht) (annulusTimeWeight_bound l t).1
      simp only [mul_add, mul_sub] at h
      have hm : w t * (H t / (2*t)) = w t/(2*t) * H t := by ring
      rw [hm] at h
      exact h
    have hEq := intervalIntegral.integral_sub (hDInt.add hHDiv) hRInt
    rw [hEq, intervalIntegral.integral_add hDInt hHDiv] at h'
    exact h'
  have hIBP : (∫ t in a..b, w t * HD t) = -(∫ t in a..b, deriv w t * H t) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => ((annulusTimeWeight_smooth l).differentiable (by simp) t).hasDerivAt)
      (fun t ht => hDer t (by rwa [uIcc_of_le hab] at ht))
      (hwD.intervalIntegrable a b) hDI
    simpa only [w, a, b, annulusTimeWeight_left, annulusTimeWeight_right,
      zero_mul, sub_self, zero_sub] using h
  have hBoundD : -(∫ t in a..b, deriv w t * H t) ≤ (D/l) * ∫ t in a..b, H t := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab (hHw.continuousOn_mul hwD.continuousOn).neg (hHw.const_mul _)
    intro t ht
    change -(deriv w t * H t) ≤ (D/l)*H t
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hD' l hl t))
      (hH t ⟨ha.le.trans ht.1,ht.2⟩)
  have hBoundQ : (∫ t in a..b, (w t/(2*t)) * H t) ≤ (2/l) * ∫ t in a..b, H t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hHDiv (hHw.const_mul _)
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (hH t ⟨ha.le.trans ht.1,ht.2⟩)
    have ht' : 0 < t := ha.trans_le ht.1
    apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
    apply (annulusTimeWeight_bound l t).2.trans
    have h₄ : l ≤ 4*t := by dsimp [a] at ht; linarith [ht.1]
    calc
      (1 : ℝ) ≤ (4*t)/l := (le_div_iff₀ hl).mpr (by simpa using h₄)
      _ = (2/l)*(2*t) := by ring
  have hHle : (∫ t in a..b, H t) ≤ ∫ t in 0..b, H t := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le (by dsimp [b]; linarith)]
    exact setIntegral_mono_set hHI.1 ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      hH t ⟨ht.1.le,ht.2⟩) (Eventually.of_forall fun t ht => ⟨ha.le.trans_lt ht.1, ht.2⟩)
  have h := hFirst.trans hComp
  rw [hIBP] at h
  have hLast := mul_le_mul_of_nonneg_left hHle
    (div_nonneg (add_nonneg hD (by norm_num : (0 : ℝ) ≤ 2)) hl.le)
  have hAdd : (D/l)*(∫ t in a..b, H t) + (2/l)*(∫ t in a..b, H t) =
      ((D+2)/l)*(∫ t in a..b, H t) := by rw [add_div, add_mul]
  change (∫ t in l/2..l, N t) ≤ (D+2)/l*(∫ t in 0..b,H t) +
    |∫ t in a..b, w t * R t|
  linarith only [h, hBoundD, hBoundQ, hLast, hAdd,
    neg_le_abs (∫ t in a..b, w t * R t)]

end YauGap.Recovery
