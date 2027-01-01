module

public import Gap.Angular.WeakOuterHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

/-- A smooth bounded composition that agrees with the identity in a
neighborhood of each value in the prescribed bounded range. -/
noncomputable def sobolevIdentityCap (M z : ℝ) : ℝ :=
  z*(1-Real.smoothTransition (z-(M+1)))*(1-Real.smoothTransition (-z-(M+1)))

theorem sobolevIdentityCap_smooth (M : ℝ) : ContDiff ℝ ∞ (sobolevIdentityCap M) := by
  exact (contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)))).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)))

theorem sobolevIdentityCap_agree {M z : ℝ} (h : |z| ≤ M) :
    sobolevIdentityCap M z = z ∧ deriv (sobolevIdentityCap M) z = 1 := by
  have h₀ := abs_le.mp h
  have he : sobolevIdentityCap M =ᶠ[𝓝 z] id := by
    filter_upwards [eventually_lt_nhds (show z < M+1 by linarith only [h₀.2]),
      eventually_gt_nhds (show -(M+1) < z by linarith only [h₀.1])] with y h₁ h₂
    have hy : y-(M+1) ≤ 0 := by linarith only [h₁]
    have hy' : -y-(M+1) ≤ 0 := by linarith only [h₂]
    simp [sobolevIdentityCap,Real.smoothTransition.zero_of_nonpos hy,
      Real.smoothTransition.zero_of_nonpos hy']
  exact ⟨he.eq_of_nhds,((hasDerivAt_id z).congr_of_eventuallyEq he).deriv⟩

theorem sobolevIdentityCap_support (M : ℝ) : HasCompactSupport (sobolevIdentityCap M) := by
  apply (isCompact_Icc (a := -(M+2)) (b := M+2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro z hz
  by_contra! hz'
  change ¬(-(M+2) ≤ z ∧ z ≤ M+2) at hz'
  rcases not_and_or.mp hz' with h | h
  · have hs : 1 ≤ -z-(M+1) := by linarith only [lt_of_not_ge h]
    exact hz (by simp [sobolevIdentityCap,Real.smoothTransition.one_of_one_le hs])
  · have hs : 1 ≤ z-(M+1) := by linarith only [lt_of_not_ge h]
    exact hz (by simp [sobolevIdentityCap,Real.smoothTransition.one_of_one_le hs])

end YauGap.Geometry
