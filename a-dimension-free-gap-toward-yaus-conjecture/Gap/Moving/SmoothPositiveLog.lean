module

public import Gap.Moving.RoundLogChain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Moving

/-- A globally smooth logarithm agreeing with the usual one on `[2a,∞)`. -/
def smoothPositiveLog (a z : ℝ) : ℝ :=
  Real.log (a+(z-a)*Real.smoothTransition ((z-a)/a))

theorem smoothPositiveLog_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (smoothPositiveLog a) := by
  let P := fun z => a+(z-a)*Real.smoothTransition ((z-a)/a)
  have hp : ContDiff ℝ ∞ P := contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)))
  refine hp.log fun z => (show 0 < P z from ?_).ne'
  by_cases hz : z ≤ a
  · change 0 < a+(z-a)*Real.smoothTransition ((z-a)/a)
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) ha.le),
      mul_zero,add_zero]
    exact ha
  · exact add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hz))
      (Real.smoothTransition.nonneg _))

theorem smoothPositiveLog_eq {a z : ℝ} (ha : 0 < a) (hz : 2*a ≤ z) :
    smoothPositiveLog a z = Real.log z := by
  have he : 1 ≤ (z-a)/a := (one_le_div ha).mpr (by linarith only [hz])
  rw [smoothPositiveLog,Real.smoothTransition.one_of_one_le he,mul_one,add_sub_cancel]

theorem smoothPositiveLog_derivs {a z : ℝ} (ha : 0 < a) (hz : 2*a < z) :
    deriv (smoothPositiveLog a) z = z⁻¹ ∧ deriv (deriv (smoothPositiveLog a)) z = -(z^2)⁻¹ := by
  have hf : smoothPositiveLog a =ᶠ[𝓝 z] Real.log := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact smoothPositiveLog_eq ha hy.le
  have hder : deriv (smoothPositiveLog a) =ᶠ[𝓝 z] (fun y => y⁻¹) := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    have he : smoothPositiveLog a =ᶠ[𝓝 y] Real.log := by
      filter_upwards [Ioi_mem_nhds hy] with q hq
      exact smoothPositiveLog_eq ha hq.le
    rw [he.deriv_eq,Real.deriv_log]
  exact ⟨hf.deriv_eq.trans (Real.deriv_log _),hder.deriv_eq.trans
    (hasDerivAt_inv (by linarith only [ha,hz] : z ≠ 0)).deriv⟩

theorem positive_log_difference {μ x y : ℝ} (hμ : 0 < μ) (hx : μ ≤ x) (hy : μ ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y|/μ := by
  have hx₀ := hμ.trans_le hx
  have hy₀ := hμ.trans_le hy
  rw [abs_le']
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)
    rw [Real.log_div hx₀.ne' hy₀.ne',div_sub_one hy₀.ne'] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self _) hy₀.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hμ hy))
  · have h := Real.log_le_sub_one_of_pos (div_pos hy₀ hx₀)
    rw [Real.log_div hy₀.ne' hx₀.ne',div_sub_one hx₀.ne'] at h
    have he : y-x ≤ |x-y| := by rw [← neg_sub]; exact neg_le_abs _
    have hp := h.trans ((div_le_div_of_nonneg_right he hx₀.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hμ hx))
    linarith only [hp]

end YauGap.Moving
