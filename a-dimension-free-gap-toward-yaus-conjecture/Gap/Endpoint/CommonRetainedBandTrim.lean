module

public import Gap.Endpoint.CommonSelectedRetention

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

/-- Trimming the retained dyadic bands to a true upper amplitude bound
preserves all their weighted squared mass. -/
theorem retained_amplitude_trim {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) (a : Ω → ℝ) (N : ℕ) (R : Finset ℕ)
    (hTop : ∀ᵐ x ∂τ, |a x| < amplitudeLevel N) :
    (∑ i ∈ R.filter (fun i => i < N), ENNReal.ofReal (amplitudeLevel i)^2 *
        τ {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) =
      ∑ i ∈ R, ENNReal.ofReal (amplitudeLevel i)^2 *
        τ {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)} := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i < N
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    have hZ : τ {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hTop] with x hx hBand
      have hM := amplitudeLevel_strictMono.monotone (Nat.le_of_not_gt h)
      exact (not_lt_of_ge (hM.trans (hBand.1.trans (le_abs_self _)))) hx
    rw [hZ,mul_zero]

/-- The dyadic weights on a retained finite list satisfy the original
geometric terminal-error estimate uniformly in the list length. -/
theorem retained_amplitude_weight_sum (R : Finset ℕ) {s α : ℝ}
    (hs : 0 < s) (hα : 0 ≤ α)
    (hR : ∀ i ∈ R, s*(amplitudeLevel i)^2 ≤ α) :
    s*(∑ i ∈ R,(amplitudeLevel i)^2) ≤ 2*α := by
  classical
  by_cases hEmpty : R.Nonempty
  · let j := R.max' hEmpty
    have hj : j ∈ R := R.max'_mem hEmpty
    have hS : R ⊆ Finset.range (j+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (R.le_max' i hi))
    have hSum : ∀ k : ℕ, (∑ i ∈ Finset.range (k+1),(amplitudeLevel i)^2) ≤ 2*(amplitudeLevel k)^2 := by
      intro k
      induction k with
      | zero => norm_num [amplitudeLevel]
      | succ k ih =>
        rw [Finset.sum_range_succ, amplitudeLevel_succ]
        nlinarith only [ih, sq_nonneg (amplitudeLevel k)]
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => sq_nonneg (amplitudeLevel i))
    calc
      _ ≤ s*(2*(amplitudeLevel j)^2) :=
        mul_le_mul_of_nonneg_left (hb.trans (hSum j)) hs.le
      _ = 2*(s*(amplitudeLevel j)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hR j hj) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
    simp only [Finset.sum_empty,mul_zero]
    positivity

end YauGap.Endpoint
