module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- The one-sided amplitude test used for the exceptional centers in (P:23).
Its return to zero occurs on a longer positive interval, so the negative
part of the derivative is at most the inverse length. -/
theorem exists_compact_positive_amplitude_test {a b L : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hL : 1 ≤ L) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ Ioi 0 ∧ (∀ x, 0 ≤ Φ x) ∧ (∀ x, |deriv Φ x| ≤ 1) ∧
      ∀ x, (if x ∈ Icc a b then (1 : ℝ) else 0) - 1 / L ≤ deriv Φ x := by
  let c := (a + b) / 2
  let ζ : ContDiffBump c :=
    ⟨(b - a) / 2 + a / 8, (b - a) / 2 + a / 4,
      by linarith, by linarith⟩
  let U := b + a / 4
  let B := U + 1
  have hU : 0 < U := by dsimp [U]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hLpos : 0 < L := by linarith
  have hζOne (x : ℝ) (hx : x ∈ Icc a b) : ζ x = 1 := by
    apply ζ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x - (a + b) / 2| ≤ (b - a) / 2 + a / 8
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hζLeft (x : ℝ) (hx : x ≤ a / 2) : ζ x = 0 := by
    apply ζ.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonpos (by dsimp [c]; linarith)]
    change (b - a) / 2 + a / 4 ≤ -(x - (a + b) / 2)
    linarith
  have hζRight (x : ℝ) (hx : U ≤ x) : ζ x = 0 := by
    apply ζ.zero_of_le_dist
    rw [Real.dist_eq, abs_of_nonneg (by dsimp [c, U] at *; linarith)]
    change (b - a) / 2 + a / 4 ≤ x - (a + b) / 2
    dsimp [U] at hx
    linarith
  let G := fun x : ℝ => ∫ t in 0..x, ζ t
  have hG' (x : ℝ) : HasDerivAt G (ζ x) x :=
    intervalIntegral.integral_hasDerivAt_right (ζ.continuous.intervalIntegrable _ _)
      ζ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ζ.continuous.continuousAt
  have hGsmooth : ContDiff ℝ ∞ G := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hG' x).differentiableAt, ?_⟩
    rw [show deriv G = ⇑ζ from funext fun x => (hG' x).deriv]
    exact ζ.contDiff
  have hGmono : Monotone G := by
    intro x y hxy
    have hadd : G x + (∫ t in x..y, ζ t) = G y :=
      intervalIntegral.integral_add_adjacent_intervals (ζ.continuous.intervalIntegrable _ _)
        (ζ.continuous.intervalIntegrable _ _)
    have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy ζ.nonneg'
    linarith
  have hGLeft (x : ℝ) (hx : x ≤ a / 2) : G x = 0 := by
    change (∫ t in 0..x, ζ t) = 0
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro y hy
    apply hζLeft
    exact hy.2.trans (max_le (by linarith) hx)
  have hGRight (x : ℝ) (hx : U ≤ x) : G x = G U := by
    have hzero : (∫ t in U..x, ζ t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro y hy
      apply hζRight
      rw [uIcc_of_le hx] at hy
      exact hy.1
    have hadd : G U + (∫ t in U..x, ζ t) = G x :=
      intervalIntegral.integral_add_adjacent_intervals (ζ.continuous.intervalIntegrable _ _)
        (ζ.continuous.intervalIntegrable _ _)
    simpa only [hzero, add_zero] using hadd.symm
  let translate := fun x : ℝ => (x - B) / L
  let Φ := fun x : ℝ => G x - G (translate x)
  have hSmoothTranslate : ContDiff ℝ ∞ translate := by
    unfold translate
    fun_prop
  have hLeft (x : ℝ) (hx : x ≤ a / 2) : Φ x = 0 := by
    have hTrans : translate x ≤ a / 2 := by
      change (x - B) / L ≤ a / 2
      apply (div_le_iff₀ hLpos).2
      nlinarith
    simp only [Φ, hGLeft _ hx, hGLeft _ hTrans, sub_self]
  let upper := B + L * U
  have hRight (x : ℝ) (hx : upper ≤ x) : Φ x = 0 := by
    have hUx : U ≤ x := by dsimp [upper, B] at *; nlinarith
    have hTrans : U ≤ translate x := by
      change U ≤ (x - B) / L
      apply (le_div_iff₀ hLpos).2
      dsimp [upper] at hx
      linarith
    simp only [Φ, hGRight _ hUx, hGRight _ hTrans, sub_self]
  have hsupp : Function.support Φ ⊆ Icc (a / 2) upper := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hx (hLeft _ h.le)
    · by_contra! h
      exact hx (hRight _ h.le)
  have htsupp : tsupport Φ ⊆ Icc (a / 2) upper := closure_minimal hsupp isClosed_Icc
  have hΦ' (x : ℝ) : deriv Φ x = ζ x - ζ (translate x) * L⁻¹ := by
    have hTranslate' : HasDerivAt translate L⁻¹ x := by
      simpa [translate, div_eq_mul_inv] using
        ((hasDerivAt_id x).sub_const B).mul_const L⁻¹
    exact ((hG' x).sub ((hG' (translate x)).comp x hTranslate')).deriv
  have htail (x : ℝ) : ζ (translate x) * L⁻¹ ≤ 1 / L := by
    simpa only [one_mul, one_div] using
      mul_le_mul_of_nonneg_right (ζ.le_one (x := translate x)) (inv_nonneg.mpr hLpos.le)
  refine ⟨Φ, hGsmooth.sub (hGsmooth.comp hSmoothTranslate),
    isCompact_Icc.of_isClosed_subset isClosed_closure htsupp,
    htsupp.trans (fun x hx => by exact (show 0 < a / 2 by positivity).trans_le hx.1),
    ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ≤ a / 2
    · rw [hLeft x hx]
    · have hTrans : translate x ≤ x := by
        change (x - B) / L ≤ x
        apply (div_le_iff₀ hLpos).2
        have hxpos : 0 < x := by linarith
        nlinarith
      exact sub_nonneg.mpr (hGmono hTrans)
  · intro x
    rw [hΦ']
    apply abs_le.mpr
    have hnonneg : 0 ≤ ζ (translate x) * L⁻¹ := by
      exact mul_nonneg (ζ.nonneg' _) (inv_nonneg.mpr hLpos.le)
    have hdiv : 1 / L ≤ 1 := (div_le_iff₀ hLpos).2 (by simpa using hL)
    exact ⟨by linarith [htail x, ζ.nonneg' x], by linarith [ζ.le_one (x := x)]⟩
  · intro x
    rw [hΦ']
    by_cases hx : x ∈ Icc a b
    · rw [ite_eq_left hx, hζOne x hx]
      linarith [htail x]
    · rw [ite_eq_right hx]
      linarith [htail x, ζ.nonneg' x]

/-- Convert the vanishing derivative pairings in the exceptional-center
argument to the positive energy mass in an arbitrary fixed amplitude
interval. This takes the input limit at fixed test and only then makes the
return-to-zero interval long. -/
theorem amplitude_band_mass_vanishes_of_derivative_pairings
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (ν n)]
    (amplitude : ∀ n, Ω n → ℝ) (hmeas : ∀ n, Measurable (amplitude n))
    {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hab : a ≤ b)
    (hmass : ∀ n, (ν n).real univ ≤ M)
    (hpair : ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ioi 0 → (∀ x, 0 ≤ Φ x) → (∀ x, |deriv Φ x| ≤ 1) →
      Tendsto (fun n => ∫ x, deriv Φ (amplitude n x) ∂ν n) atTop (𝓝 0)) :
    Tendsto (fun n => (ν n).real {x | amplitude n x ∈ Icc a b}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt
    (show (0 : ℝ) < ε / (2 * (M + 1)) by positivity)
  let L := (N : ℝ) + 1
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [Nat.cast_nonneg N (α := ℝ)]
  have hL' : 0 ≤ 1 / L := by unfold L; positivity
  have hLM : (1 / L) * M ≤ ε / 2 := by
    calc
      (1 / L) * M ≤ (ε / (2 * (M + 1))) * M :=
        mul_le_mul_of_nonneg_right hN.le hM
      _ ≤ ε / 2 := by
        have hD : 0 < 2 * (M + 1) := by positivity
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hD).2 (by nlinarith)
  obtain ⟨Φ, hSmooth, hCompact, hSupport, hnonneg, hbound, hDeriv⟩ :=
    exists_compact_positive_amplitude_test ha hab hL
  have hContinuous := hSmooth.continuous_deriv (by simp)
  filter_upwards [(hpair Φ hSmooth hCompact hSupport hnonneg hbound).eventually_lt_const
    (show 0 < ε / 2 by positivity)] with n hn
  let s := (amplitude n) ⁻¹' Icc a b
  have hs : MeasurableSet s := measurableSet_Icc.preimage (hmeas n)
  have hIntegrable : Integrable (fun x => deriv Φ (amplitude n x)) (ν n) :=
    Integrable.of_bound (hContinuous.measurable.comp (hmeas n)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hbound (amplitude n x))
  have hIndicator : Integrable (s.indicator (fun _ => (1 : ℝ))) (ν n) :=
    (integrable_const _).indicator hs
  have hIntegral :
      (∫ x, s.indicator (fun _ => (1 : ℝ)) x - 1 / L ∂ν n) ≤
        ∫ x, deriv Φ (amplitude n x) ∂ν n := by
    apply integral_mono (hIndicator.sub (integrable_const _)) hIntegrable
    intro x
    by_cases hx : x ∈ s
    · change s.indicator (fun _ => (1 : ℝ)) x - 1 / L ≤ deriv Φ (amplitude n x)
      rw [indicator_of_mem hx]
      simpa only [ite_eq_left (show amplitude n x ∈ Icc a b from hx)] using hDeriv (amplitude n x)
    · change s.indicator (fun _ => (1 : ℝ)) x - 1 / L ≤ deriv Φ (amplitude n x)
      rw [indicator_of_notMem hx]
      simpa only [ite_eq_right (show amplitude n x ∉ Icc a b from hx)] using hDeriv (amplitude n x)
  have hSub :
      (∫ x, s.indicator (fun _ => (1 : ℝ)) x - 1 / L ∂ν n) =
        (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂ν n) - ∫ _ : Ω n, 1 / L ∂ν n :=
    integral_sub hIndicator (integrable_const _)
  rw [hSub, integral_indicator_const _ hs, integral_const, smul_eq_mul, smul_eq_mul, mul_one] at hIntegral
  have hm := (mul_le_mul_of_nonneg_left (hmass n) hL').trans hLM
  rw [mul_comm] at hm
  have hmassNonneg : 0 ≤ (ν n).real s := ENNReal.toReal_nonneg
  change dist ((ν n).real s) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmassNonneg]
  linarith

end YauGap.Endpoint
