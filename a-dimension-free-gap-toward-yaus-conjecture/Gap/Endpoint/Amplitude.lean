module

public import Gap.Endpoint.LimitOrder
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The saturation test in §10.1 controls the discarded amplitude mass at a
threshold chosen after the finite approximation order. -/
theorem discarded_amplitude_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {power : Ω → ℝ≥0∞} (hpower : Measurable power)
    {α : ℝ≥0∞} (hα : α ≠ 0) (hαOne : α ≤ 1) :
    ν {x | α < power x} ≤ (∫⁻ x, min 1 (power x) ∂ν) / α := by
  have hs : MeasurableSet {x | α < power x} := measurableSet_lt measurable_const hpower
  have hαfinite : α ≠ ∞ := ne_top_of_le_ne_top (by simp) hαOne
  refine (ENNReal.le_div_iff_mul_le (.inl hα) (.inl hαfinite)).2 ?_
  rw [mul_comm, ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ {x | α < power x}
  · rw [indicator_of_mem hx]
    exact le_min hαOne (le_of_lt hx)
  · simp [indicator_of_notMem hx]

/-- Lower amplitudes contribute at most the squared threshold on a probability
space, so the same single signed function can be used at every retained scale
of an input. -/
theorem exists_retained_sign {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω)
    [IsProbabilityMeasure τ] (a : Ω → ℝ) (ha : Measurable a)
    (hNorm : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂τ = 1) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      let ν := τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))
      (3 / 8 : ℝ≥0∞) ≤ ν {x | (1 / 2 : ℝ) ≤ sign * a x} := by
  let ν := τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))
  have hνmass : ν univ = 1 := by simpa only [ν, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using hNorm
  let low := {x | |a x| < (1 / 2 : ℝ)}
  have lowMeas : MeasurableSet low := measurableSet_lt (continuous_abs.measurable.comp ha) measurable_const
  have hlow : ν low ≤ (1 / 4 : ℝ≥0∞) := by
    change τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2)) low ≤ 1 / 4
    rw [withDensity_apply _ lowMeas]
    have hpoint : ∀ᵐ x ∂τ.restrict low, ENNReal.ofReal (a x ^ 2) ≤ 1 / 4 := by
      filter_upwards [ae_restrict_mem lowMeas] with x hx
      rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
        norm_num [ENNReal.ofReal_div_of_pos]]
      apply ENNReal.ofReal_le_ofReal
      have h : |a x| < (1 / 2 : ℝ) := hx
      nlinarith [sq_abs (a x), abs_nonneg (a x)]
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    have hsmall : τ low ≤ 1 := by
      calc
        τ low ≤ τ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    simpa only [mul_one] using mul_le_mul' (a := (1 / 4 : ℝ≥0∞)) le_rfl hsmall
  let pos := {x | (1 / 2 : ℝ) ≤ a x}
  let neg := {x | a x ≤ -(1 / 2 : ℝ)}
  have hcover : univ ⊆ low ∪ (pos ∪ neg) := by
    intro x _
    by_cases hx : x ∈ low
    · exact Or.inl hx
    · have h : (1 / 2 : ℝ) ≤ |a x| := le_of_not_gt hx
      by_cases hp : 0 ≤ a x
      · exact Or.inr (Or.inl (show (1 / 2 : ℝ) ≤ a x by simpa only [abs_of_nonneg hp] using h))
      · have hn : a x ≤ 0 := le_of_not_ge hp
        have hneg : (1 / 2 : ℝ) ≤ -a x := by simpa only [abs_of_nonpos hn] using h
        exact Or.inr (Or.inr (show a x ≤ -(1 / 2 : ℝ) by linarith))
  have hc : (1 : ℝ≥0∞) ≤ 1 / 4 + (ν pos + ν neg) := by
    exact hνmass.ge.trans ((measure_mono hcover).trans
      ((measure_union_le _ _).trans (add_le_add hlow (measure_union_le _ _)))
      )
  by_cases hp : (3 / 8 : ℝ≥0∞) ≤ ν pos
  · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hp⟩
  · have hn : (3 / 8 : ℝ≥0∞) ≤ ν neg := by
      by_contra! hn
      have hsum : ν pos + ν neg < (3 / 8 : ℝ≥0∞) + 3 / 8 :=
        ENNReal.add_lt_add (lt_of_not_ge hp) hn
      have hfinal : (1 / 4 : ℝ≥0∞) + (ν pos + ν neg) < 1 := by
        have h₁ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
          norm_num [ENNReal.ofReal_div_of_pos]
        have h₂ : (3 / 8 : ℝ≥0∞) = ENNReal.ofReal (3 / 8 : ℝ) := by
          norm_num [ENNReal.ofReal_div_of_pos]
        have h : 1 / 4 + ((3 / 8 : ℝ≥0∞) + 3 / 8) = 1 := by
          rw [h₁, h₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        exact (ENNReal.add_lt_add_left (a := (1 / 4 : ℝ≥0∞)) (by simp) hsum).trans_eq h
      exact (not_lt_of_ge hc) hfinal
    refine ⟨-1, Or.inr rfl, ?_⟩
    have hnegEq : {x | (1 / 2 : ℝ) ≤ -1 * a x} = neg := by
      ext x
      change (1 / 2 : ℝ) ≤ -1 * a x ↔ a x ≤ -(1 / 2 : ℝ)
      rw [neg_mul, one_mul]
      constructor <;> intro h <;> linarith only [h]
    simpa only [hnegEq] using hn

/-- A uniform positive amount of the amplitude law survives both sign
selection and the saturation cutoff. The same sign is used on every retained
amplitude interval of the input. -/
theorem exists_retained_sign_after_saturation
    {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω) [IsProbabilityMeasure τ]
    (a : Ω → ℝ) (ha : Measurable a)
    (hNorm : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂τ = 1)
    {power : Ω → ℝ≥0∞} (hpower : Measurable power)
    {α : ℝ≥0∞} (hα : α ≠ 0) (hαOne : α ≤ 1)
    (hSat : (∫⁻ x, min 1 (power x) ∂τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))) / α
      ≤ 1 / 8) :
    ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      let ν := τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))
      (1 / 4 : ℝ≥0∞) ≤ ν {x | (1 / 2 : ℝ) ≤ sign * a x ∧ power x ≤ α} := by
  let ν := τ.withDensity (fun x => ENNReal.ofReal (a x ^ 2))
  obtain ⟨sign, hsgn, hsignMass⟩ := exists_retained_sign τ a ha hNorm
  refine ⟨sign, hsgn, ?_⟩
  let good := {x | (1 / 2 : ℝ) ≤ sign * a x ∧ power x ≤ α}
  let big := {x | α < power x}
  change (1 / 4 : ℝ≥0∞) ≤ ν good
  have hTailMass : ν big ≤ 1 / 8 :=
    (discarded_amplitude_mass ν hpower hα hαOne).trans hSat
  have hcover : {x | (1 / 2 : ℝ) ≤ sign * a x} ⊆ good ∪ big := by
    intro x hx
    exact (le_or_gt (power x) α).elim (fun hl => Or.inl ⟨hx, hl⟩) Or.inr
  have htotal : (3 / 8 : ℝ≥0∞) ≤ ν good + 1 / 8 :=
    (hsignMass.trans (measure_mono hcover)).trans
      ((measure_union_le _ _).trans (add_le_add_right hTailMass _))
  apply (ENNReal.le_of_add_le_add_right (by norm_num : (1 / 8 : ℝ≥0∞) ≠ ∞))
  have hsum : (1 / 4 : ℝ≥0∞) + 1 / 8 = 3 / 8 := by
    have h₁ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have h₂ : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [h₁, h₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  rwa [hsum]

/-- The retained squared dyadic weights have total at most `4/3` of the
largest squared weight. The initial dyadic scale remains arbitrary. -/
theorem sum_squared_dyadic_weights_le {M : ℝ} {N : ℕ} :
    ∑ i ∈ Finset.range (N + 1), (M * 2 ^ i) ^ 2 ≤
      (4 / 3 : ℝ) * (M * 2 ^ N) ^ 2 := by
  have hn (i : ℕ) : (M * (2 : ℝ) ^ i) ^ 2 = M ^ 2 * (4 : ℝ) ^ i := by
    rw [mul_pow, ← pow_mul, mul_comm i, pow_mul]
    norm_num
  simp_rw [hn]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ (4 : ℝ) N]
  calc
    M ^ 2 * ((4 ^ N * 4 - 1) / (4 - 1)) ≤ M ^ 2 * ((4 / 3 : ℝ) * 4 ^ N) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
    _ = (4 / 3 : ℝ) * (M ^ 2 * 4 ^ N) := by ring

end YauGap.Endpoint
