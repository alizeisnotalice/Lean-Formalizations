module

public import R552.Disk
public import R552.Monotonicity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace R552

/-- The manuscript's normalized circle point-evaluation constant. -/
def normalizedCircleEvaluation (n : ℕ) (p : ℝ) : ℝ :=
  circleEvaluation n p / (1 + (n : ℝ) * p / 2)

theorem normalizedCircleEvaluation_two (n : ℕ) : normalizedCircleEvaluation n 2 = 1 := by
  rw [normalizedCircleEvaluation, circleEvaluation_two]
  have hb : 1 + (n : ℝ) * 2 / 2 = (n : ℝ) + 1 := by ring
  rw [hb, div_self (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Given the analytic log-derivative equation and its strict bound, the
normalized constant strictly decreases on the closed range `p ≥ 1`.
The hypotheses give the equation and bound for the sum of root potentials. -/
theorem normalizedCircleEvaluation_comparison (n : ℕ) (S : ℝ → ℝ)
    (hcontinuous : ContinuousOn (circleEvaluation n) (Set.Ici 1))
    (hpos : ∀ p ≥ 1, 0 < circleEvaluation n p)
    (hlog : ∀ p > 1, HasDerivAt
      (fun q => Real.log ((1 + (n : ℝ) * q / 2) * (circleEvaluation n q)⁻¹))
      ((n : ℝ) / (2 * (1 + (n : ℝ) * p / 2)) - S p) p)
    (hbound : ∀ p > 1, S p < (n : ℝ) / (2 * (1 + (n : ℝ) * p / 2))) :
    StrictAntiOn (normalizedCircleEvaluation n) (Set.Ici 1) ∧
      (∀ p > 1, deriv (normalizedCircleEvaluation n) p < 0) ∧
      (∀ p, 1 ≤ p → p < 2 → 1 < normalizedCircleEvaluation n p) ∧
      (∀ p > 2, normalizedCircleEvaluation n p < 1) := by
  have hb (p : ℝ) (hp : 1 ≤ p) : 0 < 1 + (n : ℝ) * p / 2 := by
    have hp₀ : 0 ≤ p := by linarith
    positivity
  have hderiv : ∀ p > 1, deriv (normalizedCircleEvaluation n) p < 0 := by
    intro p hp
    let L : ℝ → ℝ := fun q => Real.log ((1 + (n : ℝ) * q / 2) * (circleEvaluation n q)⁻¹)
    have heq : (fun q => Real.exp (-L q)) =ᶠ[nhds p] normalizedCircleEvaluation n := by
      filter_upwards [Ioi_mem_nhds hp] with q hq
      have hq' : 1 ≤ q := hq.le
      have hd : 0 < (1 + (n : ℝ) * q / 2) * (circleEvaluation n q)⁻¹ :=
        mul_pos (hb q hq') (inv_pos.mpr (hpos q hq'))
      change Real.exp (-Real.log ((1 + (n:ℝ)*q/2)*(circleEvaluation n q)⁻¹)) = normalizedCircleEvaluation n q
      rw [Real.exp_neg,Real.exp_log hd,mul_inv_rev,inv_inv,normalizedCircleEvaluation]
      exact (div_eq_mul_inv _ _).symm
    have hd := ((hlog p hp).neg.exp).congr_of_eventuallyEq heq.symm
    rw [hd.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr (sub_pos.mpr (hbound p hp)))
  have hanti : StrictAntiOn (normalizedCircleEvaluation n) (Set.Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
    · have hc : Continuous (fun p : ℝ => 1 + (n : ℝ) * p / 2) := by fun_prop
      exact hcontinuous.div hc.continuousOn (fun p hp => (hb p hp).ne')
    · rw [interior_Ici]
      exact hderiv
  refine ⟨hanti, hderiv, ?_, ?_⟩
  · intro p hp₁ hp₂
    rw [← normalizedCircleEvaluation_two n]
    exact hanti hp₁ (by norm_num) hp₂
  · intro p hp
    rw [← normalizedCircleEvaluation_two n]
    exact hanti (show (2:ℝ) ∈ Set.Ici 1 by norm_num) (show p∈Set.Ici 1 from by change 1≤p; linarith) hp

end R552
