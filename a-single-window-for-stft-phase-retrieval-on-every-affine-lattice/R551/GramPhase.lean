module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace R551

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Distance modulo multiplication by a common complex scalar of norm one. -/
def phaseDistance (x y : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_ℂ‖)

theorem phaseDistance_nonneg (x y : E) : 0 ≤ phaseDistance x y := Real.sqrt_nonneg _

theorem continuous_phaseDistance : Continuous (fun p : E × E => phaseDistance p.1 p.2) := by
  unfold phaseDistance
  have h : Continuous (fun p : E × E => ⟪p.1, p.2⟫_ℂ) := continuous_inner
  exact Real.continuous_sqrt.comp
    (((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).sub
      (continuous_const.mul h.norm))

theorem phaseDistance_le (x y : E) {z : ℂ} (hz : ‖z‖ = 1) :
    phaseDistance x y ≤ ‖x - z • y‖ := by
  rw [phaseDistance, Real.sqrt_le_iff]
  refine ⟨norm_nonneg _, ?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, inner_smul_right]
  have h : (z * ⟪x, y⟫_ℂ).re ≤ ‖⟪x, y⟫_ℂ‖ := by
    simpa [norm_mul, hz] using Complex.re_le_norm (z * ⟪x, y⟫_ℂ)
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x,y⟫_ℂ‖ ≤ ‖x‖ ^ 2 - 2 * (z * ⟪x,y⟫_ℂ).re + ‖y‖ ^ 2
  linarith

theorem phaseDistance_attained (x y : E) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ phaseDistance x y = ‖x - z • y‖ := by
  let a := ⟪x, y⟫_ℂ
  suffices h : ∃ z : ℂ, ‖z‖ = 1 ∧ (z * a).re = ‖a‖ by
    obtain ⟨z, hz, hz'⟩ := h
    refine ⟨z, hz, ?_⟩
    have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖a‖ = ‖x - z • y‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hz, one_mul, inner_smul_right, show ⟪x, y⟫_ℂ = a from rfl]
      change _ = ‖x‖ ^ 2 - 2 * (z * a).re + ‖y‖ ^ 2
      rw [hz']
      ring
    rw [phaseDistance, show ⟪x, y⟫_ℂ = a from rfl, hsq, Real.sqrt_sq (norm_nonneg _)]
  by_cases ha : a = 0
  · exact ⟨1, norm_one, by simp [ha]⟩
  · have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine ⟨star a / (‖a‖ : ℂ), ?_, ?_⟩
    · simp [norm_div, Complex.norm_conj, abs_of_pos hp, hp.ne']
    · have heq : star a / (‖a‖ : ℂ) * a = (‖a‖ : ℂ) := by
        have hne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
        rw [div_mul_eq_mul_div]
        apply (div_eq_iff hne).2
        change (starRingEnd ℂ) a * a = _
        rw [Complex.conj_mul']
        ring
      rw [heq, Complex.ofReal_re]

theorem phaseDistance_eq_zero_iff (x y : E) :
    phaseDistance x y = 0 ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • y := by
  constructor
  · intro h
    obtain ⟨z, hz, heq⟩ := phaseDistance_attained x y
    exact ⟨z, hz, sub_eq_zero.mp (norm_eq_zero.mp (heq.symm.trans h))⟩
  · rintro ⟨z, hz, rfl⟩
    exact le_antisymm (by simpa using phaseDistance_le (z • y) y hz) (phaseDistance_nonneg _ _)

end R551
