module

public import Gap.Endpoint.Amplitude

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The dyadic amplitudes above the fixed lower bound (2^{-1}). -/
def amplitudeLevel (i : ℕ) : ℝ := 2 ^ i / 2

/-- The saturation moment of the actual squared-amplitude law in §10.1. -/
def amplitudeSaturationMoment {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) (a : Ω → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, min 1 (ENNReal.ofReal (s * a x ^ 2)) ∂τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))

theorem amplitudeLevel_succ (i : ℕ) : amplitudeLevel (i + 1) = 2 * amplitudeLevel i := by
  unfold amplitudeLevel
  rw [pow_succ]
  ring

theorem amplitudeLevel_pos (i : ℕ) : 0 < amplitudeLevel i := by
  unfold amplitudeLevel
  positivity

theorem amplitudeLevel_strictMono : StrictMono amplitudeLevel := by
  intro i j hij
  exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hij) (by norm_num)

theorem exists_amplitude_level {z : ℝ} (hz : 1 / 2 ≤ z) :
    ∃ i, amplitudeLevel i ≤ z ∧ z < 2 * amplitudeLevel i := by
  have hExist : ∃ i, z < amplitudeLevel i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (2 * z) (by norm_num : (1 : ℝ) < 2)
    refine ⟨i, ?_⟩
    dsimp [amplitudeLevel]
    linarith
  let j := Nat.find hExist
  have hj : z < amplitudeLevel j := Nat.find_spec hExist
  have hj0 : j ≠ 0 := by
    intro h
    rw [h] at hj
    norm_num [amplitudeLevel] at hj
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hiSmall : i < Nat.find hExist := by
    change i < j
    rw [hi]
    exact Nat.lt_succ_self _
  have hiLower : amplitudeLevel i ≤ z := le_of_not_gt (Nat.find_min hExist hiSmall)
  rw [hi, amplitudeLevel_succ] at hj
  exact ⟨i, hiLower, hj⟩

/-- The actual dyadic retained amplitude mass in §10.1, with a finite cap on
the indices coming from the selected positive scale. The normalization and
saturation inputs are the conclusions used from the selected response. -/
theorem retained_dyadic_bands_carry_mass
    {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω) [IsProbabilityMeasure τ]
    (a : Ω → ℝ) (ha : Measurable a)
    (hNorm : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂τ = 1)
    {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1)
    (hSat : (∫⁻ x, min 1 (ENNReal.ofReal (s * a x ^ 2))
        ∂τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))) / ENNReal.ofReal α ≤ 1 / 8) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∃ indices : Finset ℕ,
        (∀ i ∈ indices, s * (amplitudeLevel i) ^ 2 ≤ α) ∧
        (1 / 16 : ℝ≥0∞) ≤ ∑ i ∈ indices, ENNReal.ofReal ((amplitudeLevel i) ^ 2) *
          τ {x | amplitudeLevel i ≤ sign * a x ∧ sign * a x < 2 * amplitudeLevel i} := by
  classical
  let ν := τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))
  let power := fun x => ENNReal.ofReal (s * a x ^ 2)
  have hpower : Measurable power := (measurable_const.mul (ha.pow_const 2)).ennreal_ofReal
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hαENN : ENNReal.ofReal α ≤ 1 := ENNReal.ofReal_le_one.2 hα1
  obtain ⟨sign, hsign, hGood⟩ :=
    exists_retained_sign_after_saturation τ a ha hNorm hpower hα0 hαENN hSat
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * Real.sqrt (α / s)) (by norm_num : (1 : ℝ) < 2)
  have hCap (i : ℕ) (hi : s * amplitudeLevel i ^ 2 ≤ α) : i < N := by
    have hpow : Real.sqrt (α / s) < amplitudeLevel N := by dsimp [amplitudeLevel]; linarith
    have hi' : amplitudeLevel i ≤ Real.sqrt (α / s) := by
      have hsq : amplitudeLevel i ^ 2 ≤ α / s :=
        (le_div_iff₀ hs).2 (by simpa only [mul_comm s] using hi)
      exact (Real.le_sqrt (amplitudeLevel_pos i).le (div_nonneg hα.le hs.le)).2 hsq
    exact amplitudeLevel_strictMono.lt_iff_lt.mp (hi'.trans_lt hpow)
  let indices := (Finset.range N).filter (fun i => s * amplitudeLevel i ^ 2 ≤ α)
  let band (i : ℕ) := {x | amplitudeLevel i ≤ sign * a x ∧ sign * a x < 2 * amplitudeLevel i}
  refine ⟨sign, hsign, indices, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  let sat := {x | (1 / 2 : ℝ) ≤ sign * a x ∧ power x ≤ ENNReal.ofReal α}
  have hSquare (x : Ω) : (sign * a x) ^ 2 = a x ^ 2 := by
    rcases hsign with rfl | rfl <;> ring
  have hCover : sat ⊆ ⋃ i ∈ indices, band i := by
    intro x hSatX
    obtain ⟨i, hLower, hUpper⟩ := exists_amplitude_level hSatX.1
    have hPower : s * a x ^ 2 ≤ α :=
      (ENNReal.ofReal_le_ofReal_iff hα.le).1 hSatX.2
    have hLevel : s * amplitudeLevel i ^ 2 ≤ α := by
      have hsquare := pow_le_pow_left₀ (amplitudeLevel_pos i).le hLower 2
      rw [hSquare] at hsquare
      exact (mul_le_mul_of_nonneg_left hsquare hs.le).trans hPower
    have hi : i ∈ indices := Finset.mem_filter.2 ⟨Finset.mem_range.2 (hCap i hLevel), hLevel⟩
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hLower, hUpper⟩⟩
  have hBandMeas (i : ℕ) : MeasurableSet (band i) :=
    (measurableSet_le measurable_const (measurable_const.mul ha)).inter
      (measurableSet_lt (measurable_const.mul ha) measurable_const)
  have hBandMass (i : ℕ) :
      ν (band i) ≤ 4 * (ENNReal.ofReal (amplitudeLevel i ^ 2) * τ (band i)) := by
    change τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2)) (band i) ≤ _
    rw [withDensity_apply _ (hBandMeas i)]
    have hpoint : ∀ᵐ x ∂τ.restrict (band i), ENNReal.ofReal (a x ^ 2) ≤
        ENNReal.ofReal (4 * amplitudeLevel i ^ 2) := by
      filter_upwards [ae_restrict_mem (hBandMeas i)] with x hx
      apply ENNReal.ofReal_le_ofReal
      have H := pow_le_pow_left₀ ((amplitudeLevel_pos i).le.trans hx.1) hx.2.le 2
      rw [hSquare] at H
      nlinarith only [H]
    exact (lintegral_mono_ae hpoint).trans_eq (by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_ofNat, mul_assoc])
  have hmass : (1 / 4 : ℝ≥0∞) ≤
      4 * (∑ i ∈ indices, ENNReal.ofReal (amplitudeLevel i ^ 2) * τ (band i)) := by
    change (1 / 4 : ℝ≥0∞) ≤ ν sat at hGood
    calc
      (1 / 4 : ℝ≥0∞) ≤ ν sat := hGood
      _ ≤ ∑ i ∈ indices, ν (band i) :=
        (measure_mono hCover).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ i ∈ indices, 4 * (ENNReal.ofReal (amplitudeLevel i ^ 2) * τ (band i)) :=
        Finset.sum_le_sum fun i _ => hBandMass i
      _ = 4 * (∑ i ∈ indices, ENNReal.ofReal (amplitudeLevel i ^ 2) * τ (band i)) :=
        by rw [Finset.mul_sum]
  have hScale : (4 : ℝ≥0∞) * (1 / 16) = 1 / 4 := by
    have h₁ : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h₁, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).1
    (hScale.le.trans hmass)

/-- Retain a uniformly positive dyadic mass along the late-input diagonal.
At each order the time horizon is fixed before choosing the input, and the
truncation threshold stays below both one and that horizon divided by the
order. -/
theorem select_retained_dyadic_diagonal
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (τ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (τ n)]
    (a : ∀ n, Ω n → ℝ) (ha : ∀ n, Measurable (a n))
    (s T : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hT : ∀ j, 0 < T j)
    (hNorm : ∀ n, ∫⁻ x, ENNReal.ofReal (a n x ^ 2) ∂τ n = 1)
    (hSat : Tendsto (fun n => (amplitudeSaturationMoment (τ n) (a n) (s n)).toReal)
      atTop (𝓝 0))
    (eventualEstimate : ℕ → ℕ → Prop)
    (hest : ∀ J, ∀ᶠ n in atTop, eventualEstimate J n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ α : ℕ → ℝ, ∀ J, 0 < α J ∧ α J ≤ 1 ∧ α J / T J ≤ 1 / (J + 1 : ℝ) ∧
        eventualEstimate J (σ J) ∧
        (7 ≤ J → ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
          ∃ indices : Finset ℕ, (∀ i ∈ indices, s (σ J) * amplitudeLevel i ^ 2 ≤ α J) ∧
            (1 / 16 : ℝ≥0∞) ≤ ∑ i ∈ indices, ENNReal.ofReal (amplitudeLevel i ^ 2) *
              τ (σ J) {x | amplitudeLevel i ≤ sign * a (σ J) x ∧
                sign * a (σ J) x < 2 * amplitudeLevel i}) := by
  let ε n := (amplitudeSaturationMoment (τ n) (a n) (s n)).toReal
  have hFinite (n : ℕ) : amplitudeSaturationMoment (τ n) (a n) (s n) ≠ ∞ := by
    apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
    unfold amplitudeSaturationMoment
    calc
      ∫⁻ x, min 1 (ENNReal.ofReal (s n * a n x ^ 2))
          ∂(τ n).withDensity (fun x => ENNReal.ofReal (a n x ^ 2)) ≤
          ∫⁻ _ : Ω n, (1 : ℝ≥0∞) ∂(τ n).withDensity (fun x => ENNReal.ofReal (a n x ^ 2)) :=
        lintegral_mono fun _ => min_le_left _ _
      _ = 1 := by
        rw [lintegral_const, one_mul, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ, hNorm n]
  obtain ⟨σ, hσ, α, hα⟩ :=
    select_retained_amplitude_diagonal ε T eventualEstimate hSat hT hest
  refine ⟨σ, hσ, α, ?_⟩
  intro J
  obtain ⟨hα0, hα1, hTime, hRatio, hChosen⟩ := hα J
  refine ⟨hα0, hα1, hTime, hChosen, ?_⟩
  intro hLate
  have hStage : (8 : ℝ) ≤ (J : ℝ) + 1 := by
    have hJ : (7 : ℝ) ≤ J := by exact_mod_cast hLate
    linarith
  have hRate : ε (σ J) / α J ≤ 1 / 8 :=
    hRatio.trans (one_div_le_one_div_of_le (by norm_num) hStage)
  refine retained_dyadic_bands_carry_mass (τ (σ J)) (a (σ J)) (ha (σ J)) (hNorm (σ J))
    (hs (σ J)) hα0 hα1 ?_
  change amplitudeSaturationMoment (τ (σ J)) (a (σ J)) (s (σ J)) / ENNReal.ofReal (α J) ≤ 1 / 8
  have hh := ENNReal.ofReal_le_ofReal hRate
  rwa [show (ENNReal.ofReal (1 / 8 : ℝ)) = 1 / 8 by norm_num [ENNReal.ofReal_div_of_pos],
    ENNReal.ofReal_div_of_pos hα0, show ENNReal.ofReal (ε (σ J)) =
      amplitudeSaturationMoment (τ (σ J)) (a (σ J)) (s (σ J)) from
        ENNReal.ofReal_toReal (hFinite (σ J))] at hh

end YauGap.Endpoint
