module
public import Gap.Recovery.Section10.ActualPhaseP32FixedProfiles
@[expose] public noncomputable section
namespace YauGap.Recovery
open scoped ContDiff
theorem phaseCos_deriv (freq v:ℝ):deriv (phaseCos freq) v=-freq*phaseSin freq v:=by
  have he:HasDerivAt (fun x:ℝ=>freq*x) freq v:=by simpa using (hasDerivAt_id v).const_mul freq
  have h:=he.cos
  change deriv (fun x=>Real.cos (freq*x)) v=_
  simpa [phaseCos,phaseSin,mul_comm,mul_neg,neg_mul] using h.deriv
theorem phaseSin_deriv (freq v:ℝ):deriv (phaseSin freq) v=freq*phaseCos freq v:=by
  have he:HasDerivAt (fun x:ℝ=>freq*x) freq v:=by simpa using (hasDerivAt_id v).const_mul freq
  have h:=he.sin
  change deriv (fun x=>Real.sin (freq*x)) v=_
  simpa [phaseCos,phaseSin,mul_comm] using h.deriv
theorem phaseCos_deriv_bound (freq v:ℝ):|deriv (phaseCos freq) v|≤|freq|:=by
  rw [phaseCos_deriv,abs_mul,abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (phaseSin_bound freq v)
theorem phaseSin_deriv_bound (freq v:ℝ):|deriv (phaseSin freq) v|≤|freq|:=by
  rw [phaseSin_deriv,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (phaseCos_bound freq v)
theorem phaseCos_second_deriv_bound (freq v:ℝ):|deriv (deriv (phaseCos freq)) v|≤|freq|^2:=by
  have he:deriv (phaseCos freq)=(fun x=>-freq*phaseSin freq x):=funext (phaseCos_deriv freq)
  rw [he,deriv_const_mul _ ((phaseSin_smooth freq).differentiable (by simp) v),abs_mul,abs_neg,pow_two]
  exact mul_le_mul_of_nonneg_left (phaseSin_deriv_bound freq v) (abs_nonneg _)
theorem phaseSin_second_deriv_bound (freq v:ℝ):|deriv (deriv (phaseSin freq)) v|≤|freq|^2:=by
  have he:deriv (phaseSin freq)=(fun x=>freq*phaseCos freq x):=funext (phaseSin_deriv freq)
  rw [he,deriv_const_mul _ ((phaseCos_smooth freq).differentiable (by simp) v),abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_left (phaseCos_deriv_bound freq v) (abs_nonneg _)
end YauGap.Recovery
