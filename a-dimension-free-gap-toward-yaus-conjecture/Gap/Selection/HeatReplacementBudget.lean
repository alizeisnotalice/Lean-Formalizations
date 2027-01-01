module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace YauGap.Selection

/-- The logarithmic denominator absorbs the integrated Fisher error of
order `sqrt h`, uniformly down to the initial endpoint. -/
theorem sqrt_le_log_bound {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    Real.sqrt h ≤ 2/(1+|Real.log h|) := by
  let v := -(Real.log h)/2
  have hLog : Real.log h ≤ 0 := Real.log_nonpos hh.le h₁
  have hAbs : |Real.log h| = 2*v := by
    rw [abs_of_nonpos hLog]
    dsimp [v]
    ring
  have hExp : Real.exp v * Real.sqrt h = 1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hh, ← Real.exp_add]
    have hZero : v + Real.log h * (1/2 : ℝ) = 0 := by dsimp [v]; ring
    rw [hZero, Real.exp_zero]
  have hBound : 1+|Real.log h| ≤ 2 * Real.exp v := by
    rw [hAbs]
    linarith only [Real.add_one_le_exp v]
  apply (le_div_iff₀ (by positivity : 0 < 1+|Real.log h|)).2
  calc
    _ = (1+|Real.log h|) * Real.sqrt h := mul_comm _ _
    _ ≤ (2 * Real.exp v) * Real.sqrt h :=
      mul_le_mul_of_nonneg_right hBound (Real.sqrt_nonneg _)
    _ = 2 := by rw [mul_assoc, hExp, mul_one]

/-- The absolute constant that converts the logarithmic moment of the
heat density into the mass above `t^(-3/4)`. -/
noncomputable def logTailConstant : ℝ := 4*(1+(Real.log 2)⁻¹)

theorem logTailConstant_nonneg : 0 ≤ logTailConstant := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logTailConstant
  positivity

/-- Pointwise comparison of the heat-density excess and the logarithmic
moment. The input `p` is the positive-time density, and `t` is bounded by
one half as in Proposition 3.2. -/
theorem heat_density_excess_le_log_moment {p t : ℝ} (hp : 0 ≤ p)
    (ht : 0 < t) (ht₁ : t ≤ 1/2) :
    max 0 (p-t^(-3/4 : ℝ)) ≤
      logTailConstant * (p * max 0 (Real.log (Real.sqrt t*p))) / (1+|Real.log t|) := by
  have hDen : 0 < 1+|Real.log t| := by positivity
  have hLog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog : Real.log t ≤ -(Real.log 2) := by
    have h := Real.log_le_log ht ht₁
    rwa [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
  have hAbs : |Real.log t| = -(Real.log t) := abs_of_nonpos (by linarith only [hLog, hLog₂])
  have hAbs₂ : Real.log 2 ≤ |Real.log t| := by rw [hAbs]; linarith only [hLog]
  have hfactor : 1+|Real.log t| ≤ logTailConstant * (|Real.log t|/4) := by
    have hquot : 1 ≤ (Real.log 2)⁻¹ * |Real.log t| := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (le_div_iff₀ hLog₂).2 (by simpa using hAbs₂)
    unfold logTailConstant
    nlinarith only [hquot]
  by_cases h : p ≤ t^(-3/4 : ℝ)
  · rw [max_eq_left (sub_nonpos.mpr h)]
    exact div_nonneg (mul_nonneg logTailConstant_nonneg
      (mul_nonneg hp (le_max_left _ _))) hDen.le
  · have hp₀ := (Real.rpow_pos_of_pos ht (-3/4 : ℝ)).trans (lt_of_not_ge h)
    have hLp : Real.log (t^(-3/4 : ℝ)) ≤ Real.log p :=
      Real.log_le_log (Real.rpow_pos_of_pos ht _) (le_of_lt (lt_of_not_ge h))
    have hinside : |Real.log t|/4 ≤ Real.log (Real.sqrt t*p) := by
      rw [Real.log_mul (Real.sqrt_pos.2 ht).ne' hp₀.ne', Real.sqrt_eq_rpow, Real.log_rpow ht, hAbs]
      rw [Real.log_rpow ht] at hLp
      linarith only [hLp]
    have hPos : 1+|Real.log t| ≤ logTailConstant * max 0 (Real.log (Real.sqrt t*p)) :=
      hfactor.trans (mul_le_mul_of_nonneg_left (hinside.trans (le_max_right _ _)) logTailConstant_nonneg)
    have hRes : p ≤
        logTailConstant * (p * max 0 (Real.log (Real.sqrt t*p))) / (1+|Real.log t|) := by
      apply (le_div_iff₀ hDen).2
      exact (mul_le_mul_of_nonneg_left hPos hp).trans_eq (by ring)
    refine le_trans ?_ hRes
    exact max_le hp (sub_le_self _ (Real.rpow_nonneg ht.le _))

/-- The time singularity of the truncated heat equation integrates to
the exponent one eighth in the replacement estimate. -/
theorem heat_gradient_time_budget {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    (∫ t : ℝ in a..b, t^(-7/8 : ℝ)) ≤ 8*b^(1/8 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  have h : 0 ≤ a^(1/8 : ℝ) := Real.rpow_nonneg ha.le _
  linarith only [h]

/-- The positive-test replacement bound from the two integrated cutoff
identities on each strictly positive time interval. Here `level` is
`t^(-3/4) ω{p_t > t^(-3/4)} / t`, and `excess` is the excess mass of
the heated density above that level. -/
theorem oneSided_replacement_from_truncation
    (truncated excess level : ℝ → ℝ)
    {initial C G h : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hh : 0 < h) (hh₁ : h ≤ 1/2)
    (hInitial : Tendsto truncated (𝓝[>] (0 : ℝ)) (𝓝 initial))
    (hExcess : ∀ t > 0, 0 ≤ excess t)
    (hLogMoment : excess h ≤ C/(1+|Real.log h|))
    (hLevel : ∀ a, 0 < a → a < h →
      (∫ t in a..h, level t) / 4 ≤ excess h-excess a + 2*C*(Real.sqrt h-Real.sqrt a))
    (hSpatial : ∀ a, 0 < a → a < h →
      truncated a - truncated h ≤ C*G*(∫ t : ℝ in a..h, t^(-7/8 : ℝ)) +
        (3/4)*(∫ t in a..h, level t)) :
    initial - truncated h ≤ 15*C/(1+|Real.log h|) + 8*C*G*h^(1/8 : ℝ) := by
  let D := 1+|Real.log h|
  have hD : 0 < D := by unfold D; positivity
  have hSqrt := sqrt_le_log_bound hh (by linarith only [hh₁])
  have hTime (a : ℝ) (ha : 0 < a) (ha' : a < h) :
      truncated a ≤ truncated h + 15*C/D + 8*C*G*h^(1/8 : ℝ) := by
    have hl := hLevel a ha ha'
    have hs := hSpatial a ha ha'
    have he := hExcess a ha
    have hLog : excess h ≤ C/D := hLogMoment
    have hGrad := mul_le_mul_of_nonneg_left (heat_gradient_time_budget ha ha'.le)
      (mul_nonneg hC hG)
    have hS := mul_le_mul_of_nonneg_left (sub_le_self (Real.sqrt h) (Real.sqrt_nonneg a))
      (by positivity : 0 ≤ 2*C)
    have hS' := mul_le_mul_of_nonneg_left hSqrt (by positivity : 0 ≤ 2*C)
    have hCalc : 2*C*(2/D) = 4*(C/D) := by ring
    have hCalc' : 15*C/D = 15*(C/D) := by ring
    have hCalc'' : C*G*(8*h^(1/8 : ℝ)) = 8*C*G*h^(1/8 : ℝ) := by ring
    rw [hCalc] at hS'
    rw [hCalc', ← hCalc'']
    linarith only [hl, hs, he, hLog, hGrad, hS, hS']
  have hEv : ∀ᶠ a in 𝓝[>] (0 : ℝ), truncated a ≤ truncated h + 15*C/D + 8*C*G*h^(1/8 : ℝ) := by
    have h₀ : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
    have h₁ : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < h :=
      (gt_mem_nhds hh).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₀,h₁] with a ha hah
    exact hTime a ha hah
  have hBound := le_of_tendsto hInitial hEv
  change initial-truncated h ≤ 15*C/D + 8*C*G*h^(1/8 : ℝ)
  linarith only [hBound]

end YauGap.Selection
