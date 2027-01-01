module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Real
open scoped ContDiff

@[expose] public section

namespace YauGap

/-- Smooth hinge with derivative between zero and one, regularized entirely
outside the preserved side. -/
noncomputable def monotoneHinge (ε x : ℝ) : ℝ :=
  ∫ u in 0..x, smoothTransition (u/ε)

theorem monotoneHinge_hasDerivAt (ε x : ℝ) :
    HasDerivAt (monotoneHinge ε) (smoothTransition (x/ε)) x := by
  have h : Continuous (fun u : ℝ ↦ smoothTransition (u/ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem monotoneHinge_smooth (ε : ℝ) : ContDiff ℝ ∞ (monotoneHinge ε) := by
  exact contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (monotoneHinge_hasDerivAt ε x).differentiableAt, by
      simp_rw [funext fun x ↦ (monotoneHinge_hasDerivAt ε x).deriv]
      exact (smoothTransition.contDiff).comp (contDiff_id.div_const ε)⟩

theorem monotoneHinge_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    monotoneHinge ε x = 0 := by
  rw [monotoneHinge, intervalIntegral.integral_symm]
  trans -(∫ u in x..0, (0 : ℝ))
  · congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx] at hu
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu.2 hε.le)
  · simp

theorem monotoneHinge_le {ε x : ℝ} (hx : 0 ≤ x) : monotoneHinge ε x ≤ x := by
  have h : Continuous (fun u : ℝ ↦ smoothTransition (u/ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hb := intervalIntegral.integral_mono_on (μ := volume) hx (h.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1:ℝ))) (fun u _ ↦ smoothTransition.le_one (u/ε))
  simpa only [monotoneHinge, intervalIntegral.integral_const, sub_zero,smul_eq_mul,mul_one] using hb

theorem monotoneHinge_approx_lower {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    x-ε ≤ monotoneHinge ε x := by
  have h : Continuous (fun u : ℝ ↦ smoothTransition (u/ε)) :=
    smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hnon (y : ℝ) (hy : 0 ≤ y) : 0 ≤ monotoneHinge ε y :=
    intervalIntegral.integral_nonneg_of_forall hy (fun u ↦ smoothTransition.nonneg (u/ε))
  by_cases hxe : x ≤ ε
  · exact (sub_nonpos.mpr hxe).trans (hnon x hx)
  have h' : ε ≤ x := le_of_not_ge hxe
  have he : (∫ u in ε..x, smoothTransition (u/ε)) = x-ε := by
    trans ∫ u in ε..x, (1:ℝ)
    · apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le h'] at hu
      exact smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by simpa using hu.1))
    · simp [intervalIntegral.integral_const]
  have hbreak := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (h.intervalIntegrable 0 ε)
    (h.intervalIntegrable ε x)
  rw [he] at hbreak
  change monotoneHinge ε ε + (x-ε) = monotoneHinge ε x at hbreak
  linarith only [hbreak,hnon ε hε.le]

noncomputable def monotoneClip (ε a h : ℝ) : ℝ :=
  a - monotoneHinge ε (a-h) + monotoneHinge ε (-a-h)

theorem monotoneClip_odd (ε a h : ℝ) : monotoneClip ε (-a) h = -monotoneClip ε a h := by
  unfold monotoneClip
  rw [neg_neg]
  abel

theorem monotoneClip_abs_le {ε a h : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) :
    |monotoneClip ε a h| ≤ h+ε := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : |monotoneClip ε x h| ≤ h+ε := by
    rw [monotoneClip, monotoneHinge_zero hε (by linarith : -x-h ≤ 0), add_zero]
    by_cases hw : x ≤ h
    · rw [monotoneHinge_zero hε (sub_nonpos.mpr hw), sub_zero, abs_of_nonneg hx]
      linarith
    · have hz : 0 ≤ x-h := sub_nonneg.mpr (le_of_not_ge hw)
      have hUpper := monotoneHinge_le (ε := ε) hz
      have hLower := monotoneHinge_approx_lower hε hz
      rw [abs_of_nonneg (by linarith only [hUpper,hh] : 0 ≤ x - monotoneHinge ε (x-h))]
      linarith
  rcases le_or_gt 0 a with ha | ha
  · exact hpos a ha
  · simpa only [monotoneClip_odd,abs_neg] using hpos (-a) (neg_nonneg.mpr ha.le)

theorem monotoneClip_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a h : V → ℝ} (ε : ℝ) (ha : ContDiff ℝ ∞ a) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (fun x ↦ monotoneClip ε (a x) (h x)) :=
  (ha.sub ((monotoneHinge_smooth ε).comp (ha.sub hh))).add
    ((monotoneHinge_smooth ε).comp (ha.neg.sub hh))

theorem monotoneClip_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a h : V → ℝ} {x : V} (ε : ℝ)
    (ha : DifferentiableAt ℝ a x) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun y ↦ monotoneClip ε (a y) (h y)) x =
      (1 - smoothTransition ((a x-h x)/ε) - smoothTransition ((-a x-h x)/ε)) • fderiv ℝ a x +
        (smoothTransition ((a x-h x)/ε) - smoothTransition ((-a x-h x)/ε)) • fderiv ℝ h x := by
  have h₁ := (monotoneHinge_hasDerivAt ε (a x-h x)).comp_hasFDerivAt x (ha.hasFDerivAt.sub hh.hasFDerivAt)
  have h₂ := (monotoneHinge_hasDerivAt ε (-a x-h x)).comp_hasFDerivAt x (ha.hasFDerivAt.neg.sub hh.hasFDerivAt)
  have hD := ((ha.hasFDerivAt.sub h₁).add h₂).fderiv
  change fderiv ℝ (fun y ↦ monotoneClip ε (a y) (h y)) x = _ at hD
  rw [hD,sub_smul,sub_smul,sub_smul,one_smul,smul_sub,smul_sub,smul_neg]
  abel

theorem monotoneClip_coefficients {ε a h : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) :
    let u := smoothTransition ((a-h)/ε)
    let v := smoothTransition ((-a-h)/ε)
    0 ≤ 1-u-v ∧ 1-u-v ≤ 1 ∧ |u-v| ≤ 1 ∧
      (|a| ≤ h → 1-u-v = 1 ∧ u-v = 0) := by
  dsimp
  let u := smoothTransition ((a-h)/ε)
  let v := smoothTransition ((-a-h)/ε)
  have hu0 : 0 ≤ u := smoothTransition.nonneg _
  have hv0 : 0 ≤ v := smoothTransition.nonneg _
  have hu1 : u ≤ 1 := smoothTransition.le_one _
  have hv1 : v ≤ 1 := smoothTransition.le_one _
  have hw0 (j : ℝ) (hj : j ≤ 0) : smoothTransition (j/ε) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hj hε.le)
  change 0 ≤ 1-u-v ∧ 1-u-v ≤ 1 ∧ |u-v| ≤ 1 ∧ (|a| ≤ h → 1-u-v = 1 ∧ u-v = 0)
  refine ⟨?_, by linarith, abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · by_cases h1 : a ≤ h
    · have hu : u = 0 := hw0 _ (sub_nonpos.mpr h1)
      linarith
    · have hv : v = 0 := hw0 _ (by linarith [le_of_not_ge h1])
      linarith
  · intro hb
    have hu : u = 0 := hw0 _ (by linarith [(abs_le.mp hb).2])
    have hv : v = 0 := hw0 _ (by linarith [(abs_le.mp hb).1])
    simp [hu,hv]

end YauGap
