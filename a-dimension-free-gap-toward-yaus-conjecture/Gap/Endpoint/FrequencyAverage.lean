module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

/-- The nonnegative cosine test for the scalar displacement. -/
noncomputable def cosineDefect (frequency displacement : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.cos (frequency * displacement))

theorem measurable_cosineDefect :
    Measurable (Function.uncurry cosineDefect) := by
  change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 - Real.cos (p.1 * p.2)))
  exact (measurable_const.sub (Real.continuous_cos.measurable.comp
    (measurable_fst.mul measurable_snd))).ennreal_ofReal

theorem cosineDefect_le_two (k z : ℝ) : cosineDefect k z ≤ 2 := by
  unfold cosineDefect
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.neg_one_le_cos (k * z)])

/-- Integrating over the positive frequency interval; its lower endpoint has zero mass. -/
noncomputable def frequencyMeasure (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal b⁻¹ • volume.restrict (Ioc 0 b)

theorem frequencyMeasure_univ {b : ℝ} (hb : 0 < b) :
    frequencyMeasure b univ = 1 := by
  rw [frequencyMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp only [sub_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
  norm_num

theorem frequencyMeasure_isProbability {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (frequencyMeasure b) :=
  ⟨frequencyMeasure_univ hb⟩

/-- At fixed tolerance `d`, the mean cosine defect controls the probability of an
increment exceeding `d`. The mean uses an interval of length `2 / d`. -/
theorem half_le_frequencyAverage {d z : ℝ} (hd : 0 < d) (hz : d < |z|) :
    (1 / 2 : ℝ≥0∞) ≤ ∫⁻ k, cosineDefect k z ∂frequencyMeasure (2 / d) := by
  let b : ℝ := 2 / d
  have hb : 0 < b := div_pos (by norm_num) hd
  have hzn : z ≠ 0 := by
    intro hz₀
    simp [hz₀, not_lt_of_ge hd.le] at hz
  have hzabs : 0 < |z| := hd.trans hz
  let q : ℝ → ℝ := fun k => 1 - Real.cos (k * z)
  have hq : Continuous q := by
    unfold q
    fun_prop
  have hqi : Integrable q (volume.restrict (Ioc 0 b)) :=
    hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hqnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] q :=
    Eventually.of_forall fun k => sub_nonneg.mpr (Real.cos_le_one (k * z))
  have hcos : (∫ k in 0..b, Real.cos (k * z)) = Real.sin (b * z) / z := by
    rw [intervalIntegral.integral_comp_mul_right Real.cos hzn, integral_cos]
    simp [div_eq_mul_inv, mul_comm]
  have hqi_value : (∫ k in Ioc 0 b, q k) = b - Real.sin (b * z) / z := by
    rw [← intervalIntegral.integral_of_le hb.le]
    unfold q
    rw [intervalIntegral.integral_sub intervalIntegrable_const, hcos,
      intervalIntegral.integral_const, sub_zero]
    · simp
    · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have hsin : Real.sin (b * z) / z ≤ b / 2 := by
    calc
      Real.sin (b * z) / z ≤ |Real.sin (b * z) / z| := le_abs_self _
      _ = |Real.sin (b * z)| / |z| := abs_div _ _
      _ ≤ 1 / |z| := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hzabs.le
      _ ≤ 1 / d := one_div_le_one_div_of_le hd hz.le
      _ = b / 2 := by dsimp [b]; ring
  change (1 / 2 : ℝ≥0∞) ≤ ∫⁻ k, ENNReal.ofReal (q k) ∂frequencyMeasure b
  rw [frequencyMeasure, lintegral_smul_measure, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hqi hqnn, hqi_value,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
  have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hh]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 / 2 : ℝ) = b⁻¹ * (b / 2) := by field_simp
    _ ≤ b⁻¹ * (b - Real.sin (b * z) / z) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hb.le)

/-- The scalar law of the increments may vary at every input.
If all fixed frequencies have the same limiting bound, then the same bound times
two controls every fixed displacement threshold. No limit uniform in the
frequency is used. -/
theorem limsup_displacement_of_fixed_frequency
    (ν : ℕ → Measure ℝ) {M B : ℝ≥0∞} (hM : M ≠ ∞)
    (hmass : ∀ n, ν n univ ≤ M)
    (hfrequency : ∀ k : ℝ, limsup (fun n => ∫⁻ z, cosineDefect k z ∂ν n) atTop ≤ B)
    {d : ℝ} (hd : 0 < d) :
    limsup (fun n => ν n {z | d < |z|}) atTop ≤ 2 * B := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n k => ∫⁻ z, cosineDefect k z ∂ν n
  let μ := frequencyMeasure (2 / d)
  let : IsProbabilityMeasure μ := frequencyMeasure_isProbability (div_pos (by norm_num) hd)
  let (n : ℕ) : IsFiniteMeasure (ν n) :=
    (isFiniteMeasure_iff _).2 ((hmass n).trans_lt (lt_top_iff_ne_top.mpr hM))
  have hf (n : ℕ) : Measurable (F n) := measurable_cosineDefect.lintegral_prod_right
  have hbound (n : ℕ) (k : ℝ) : F n k ≤ 2 * M := by
    calc
      F n k ≤ ∫⁻ _ : ℝ, (2 : ℝ≥0∞) ∂ν n := lintegral_mono (cosineDefect_le_two k)
      _ = 2 * ν n univ := lintegral_const _
      _ ≤ 2 * M := by gcongr; exact hmass n
  have hsum : limsup (fun n => ∫⁻ k, F n k ∂μ) atTop ≤ B := by
    apply (limsup_lintegral_le (μ := μ) (fun _ => 2 * M) hf
      (fun n => Eventually.of_forall (hbound n)) ?_).trans
    · calc
        ∫⁻ k, limsup (fun n => F n k) atTop ∂μ ≤ ∫⁻ _ : ℝ, B ∂μ :=
          lintegral_mono hfrequency
        _ = B := by simp
    · simp [ENNReal.mul_ne_top, hM]
  let s : Set ℝ := {z | d < |z|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_abs.measurable
  have hlower (n : ℕ) : (1 / 2 : ℝ≥0∞) * ν n s ≤ ∫⁻ k, F n k ∂μ := by
    rw [show (∫⁻ k, F n k ∂μ) = ∫⁻ z, ∫⁻ k, cosineDefect k z ∂μ ∂ν n from
      lintegral_lintegral_swap measurable_cosineDefect.aemeasurable,
      ← lintegral_indicator_const hs]
    apply lintegral_mono
    intro z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      exact half_le_frequencyAverage hd hz
    · simp [Set.indicator_of_notMem hz]
  have hhalf :=
    (limsup_le_limsup (Eventually.of_forall hlower)).trans hsum
  rw [ENNReal.limsup_const_mul_of_ne_top (by simp)] at hhalf
  calc
    limsup (fun n => ν n s) atTop =
        2 * ((1 / 2 : ℝ≥0∞) * limsup (fun n => ν n s) atTop) := by
      rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by simp), one_mul]
    _ ≤ 2 * B := by gcongr

/-- Pass from the heat-displacement measure on the space of pairs to its exact
scalar pushforward. The underlying space may vary with the input dimension. -/
theorem limsup_displacement_of_measure_sequence
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (π : ∀ n, Measure (Ω n)) (increment : ∀ n, Ω n → ℝ)
    (hmeas : ∀ n, Measurable (increment n))
    {M B : ℝ≥0∞} (hM : M ≠ ∞) (hmass : ∀ n, π n univ ≤ M)
    (hfreq : ∀ k : ℝ,
      limsup (fun n => ∫⁻ p, cosineDefect k (increment n p) ∂π n) atTop ≤ B)
    {d : ℝ} (hd : 0 < d) :
    limsup (fun n => π n {p | d < |increment n p|}) atTop ≤ 2 * B := by
  let ν := fun n => Measure.map (increment n) (π n)
  have hνmass (n : ℕ) : ν n univ ≤ M := by
    change Measure.map (increment n) (π n) univ ≤ M
    rw [Measure.map_apply (hmeas n) MeasurableSet.univ, preimage_univ]
    exact hmass n
  have hνfreq (k : ℝ) : limsup (fun n => ∫⁻ z, cosineDefect k z ∂ν n) atTop ≤ B := by
    have hmk : Measurable (cosineDefect k) := by
      unfold cosineDefect
      exact (measurable_const.sub (Real.continuous_cos.measurable.comp
        (measurable_const.mul measurable_id))).ennreal_ofReal
    exact (limsup_congr (Eventually.of_forall fun n =>
      lintegral_map hmk (hmeas n))).le.trans (hfreq k)
  have hs : MeasurableSet {z : ℝ | d < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail (n : ℕ) : ν n {z : ℝ | d < |z|} = π n {p | d < |increment n p|} :=
    Measure.map_apply (hmeas n) hs
  rw [← limsup_congr (Eventually.of_forall htail)]
  exact limsup_displacement_of_fixed_frequency ν hM hνmass hνfreq hd

/-- The fixed-frequency passage in terms of the ordinary real integrals of the
cosine defect and the real mass of the displacement event. -/
theorem limsup_displacement_of_real_cosine_integral
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (π : ∀ n, Measure (Ω n)) (increment : ∀ n, Ω n → ℝ)
    (hmeas : ∀ n, Measurable (increment n)) {M B : ℝ}
    (hB : 0 ≤ B) (hmass : ∀ n, π n univ ≤ ENNReal.ofReal M)
    (hfreq : ∀ k : ℝ,
      limsup (fun n => ∫ p, 1 - Real.cos (k * increment n p) ∂π n) atTop ≤ B)
    {d : ℝ} (hd : 0 < d) :
    limsup (fun n => (π n {p | d < |increment n p|}).toReal) atTop ≤ 2 * B := by
  let hfinite (n : ℕ) : IsFiniteMeasure (π n) :=
    (isFiniteMeasure_iff _).2 ((hmass n).trans_lt ENNReal.ofReal_lt_top)
  have hfreq' (k : ℝ) :
      limsup (fun n => ∫⁻ p, cosineDefect k (increment n p) ∂π n) atTop ≤
        ENNReal.ofReal B := by
    let diff n := ∫⁻ p, cosineDefect k (increment n p) ∂π n
    have hdiff (n : ℕ) : diff n ≤ 2 * ENNReal.ofReal M := by
      calc
        diff n ≤ ∫⁻ _ : Ω n, (2 : ℝ≥0∞) ∂π n :=
          lintegral_mono fun p => cosineDefect_le_two k (increment n p)
        _ = 2 * π n univ := lintegral_const _
        _ ≤ 2 * ENNReal.ofReal M := by gcongr; exact hmass n
    have hdiffFinite : 2 * ENNReal.ofReal M ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have hsupFinite : limsup diff atTop ≠ ∞ :=
      ne_top_of_le_ne_top hdiffFinite (limsup_le_of_le (h := Eventually.of_forall hdiff))
    apply (ENNReal.le_ofReal_iff_toReal_le hsupFinite hB).2
    rw [← ENNReal.limsup_toReal_eq hdiffFinite (Eventually.of_forall hdiff)]
    have hreal (n : ℕ) : (diff n).toReal = ∫ p, 1 - Real.cos (k * increment n p) ∂π n := by
      let q : Ω n → ℝ := fun p => 1 - Real.cos (k * increment n p)
      have hq : Measurable q :=
        measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_const.mul (hmeas n)))
      have hnonneg (p : Ω n) : 0 ≤ q p := sub_nonneg.mpr (Real.cos_le_one _)
      have hi : Integrable q (π n) := Integrable.of_bound hq.aestronglyMeasurable 2
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg p)]
          dsimp [q]
          linarith [Real.neg_one_le_cos (k * increment n p)])
      change (∫⁻ p, ENNReal.ofReal (q p) ∂π n).toReal = _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg),
        ENNReal.toReal_ofReal (integral_nonneg hnonneg)]
    simpa only [hreal] using hfreq k
  have hdBound := limsup_displacement_of_measure_sequence π increment hmeas
    ENNReal.ofReal_ne_top hmass hfreq' hd
  rw [ENNReal.limsup_toReal_eq ENNReal.ofReal_ne_top (Eventually.of_forall
    fun n => (measure_mono (subset_univ _)).trans (hmass n))]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hdBound
  exact (ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdBound)
    (mul_nonneg (by norm_num) hB)).1 hdBound

end YauGap.Endpoint
