module

public import Gap.Angular.SobolevIdentityCap

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving

private noncomputable def denominator (b x : ℝ) : ℝ :=
  b/2+Real.smoothTransition (2*x/b-1)*(x-b/2)

private theorem denominator_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < denominator b x := by
  by_cases hx : x ≤ b/2
  · have ht : 2*x/b-1 ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ hb]
      linarith only [hx]
    rw [denominator,Real.smoothTransition.zero_of_nonpos ht,zero_mul,add_zero]
    positivity
  · have hz : 0 ≤ x-b/2 := by linarith only [lt_of_not_ge hx]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (Real.smoothTransition.nonneg _) hz)

private theorem denominator_smooth (b : ℝ) : ContDiff ℝ ∞ (denominator b) := by
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const))

private theorem denominator_eq {b x : ℝ} (hb : 0 < b) (h : b ≤ x) :
    denominator b x = x := by
  have ht : 1 ≤ 2*x/b-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hb]
    linarith only [h]
  rw [denominator,Real.smoothTransition.one_of_one_le ht,one_mul]
  ring

private noncomputable def ratioNumerator (M x : ℝ) : ℝ :=
  (1-Real.smoothTransition (x-(M+1)))*(1-Real.smoothTransition (-x-(M+1)))

private theorem ratioNumerator_support (M : ℝ) : HasCompactSupport (ratioNumerator M) := by
  apply (isCompact_Icc (a := -(M+2)) (b := M+2)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro z hz
  by_contra! hz'
  change ¬(-(M+2) ≤ z ∧ z ≤ M+2) at hz'
  rcases not_and_or.mp hz' with h | h
  · have hs : 1 ≤ -z-(M+1) := by linarith only [lt_of_not_ge h]
    exact hz (by simp [ratioNumerator,Real.smoothTransition.one_of_one_le hs])
  · have hs : 1 ≤ z-(M+1) := by linarith only [lt_of_not_ge h]
    exact hz (by simp [ratioNumerator,Real.smoothTransition.one_of_one_le hs])

private theorem ratioNumerator_eq {M x : ℝ} (h : |x| ≤ M) :
    ratioNumerator M x = 1 := by
  have hx := abs_le.mp h
  have hv : x-(M+1) ≤ 0 := by linarith only [hx.2]
  have hw : -x-(M+1) ≤ 0 := by linarith only [hx.1]
  simp [ratioNumerator,Real.smoothTransition.zero_of_nonpos hv,Real.smoothTransition.zero_of_nonpos hw]

/-- The reciprocal used on the active weight has a true smooth bounded
extension through the inactive region. Constants depend only on b and M. -/
theorem exists_local_ratio_cutoff_jet {b M : ℝ} (hb : 0 < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, b ≤ x → |x| ≤ M → ψ x = 1/x) ∧
      (∀ x, b < x → |x| ≤ M → deriv ψ x = -(x^2)⁻¹) ∧
      ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ (∀ x, |ψ x| ≤ B₀) ∧ (∀ x, |deriv ψ x| ≤ B₁) := by
  let ψ := ratioNumerator M / denominator b
  have hN : ContDiff ℝ ∞ (ratioNumerator M) :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)))
  have hψ : ContDiff ℝ ∞ ψ := hN.div (denominator_smooth b) (fun x ↦ (denominator_pos hb x).ne')
  have hψC : HasCompactSupport ψ := by
    rw [hasCompactSupport_iff_eventuallyEq]
    have hN' := hasCompactSupport_iff_eventuallyEq.mp (ratioNumerator_support M)
    filter_upwards [hN'] with x hx
    change ratioNumerator M x / denominator b x = 0
    rw [show ratioNumerator M x = 0 from hx,zero_div]
  refine ⟨ψ,hψ,hψC,?_,?_,?_⟩
  · intro x hx hM
    change ratioNumerator M x / denominator b x = _
    rw [ratioNumerator_eq hM,denominator_eq hb hx]
  · intro x hx hM
    have hx₀ : 0 < x := hb.trans hx
    have hM' := abs_le.mp hM
    have hn : ψ =ᶠ[𝓝 x] Inv.inv := by
      filter_upwards [eventually_gt_nhds hx,
        eventually_lt_nhds (show x < M+1 by linarith only [hM'.2]),
        eventually_gt_nhds (show -(M+1) < x by linarith only [hM'.1])] with z hz hzu hzl
      have hU : z-(M+1) ≤ 0 := by linarith only [hzu]
      have hL : -z-(M+1) ≤ 0 := by linarith only [hzl]
      change ratioNumerator M z / denominator b z = z⁻¹
      rw [denominator_eq hb hz.le]
      simp [ratioNumerator,Real.smoothTransition.zero_of_nonpos hU,Real.smoothTransition.zero_of_nonpos hL]
    exact (((hasDerivAt_id x).inv hx₀.ne').congr_of_eventuallyEq hn).deriv.trans (by simp [div_eq_mul_inv])
  · have hψd : ContDiff ℝ ∞ (deriv ψ) := (show ContDiff ℝ ((∞ : ℕ∞ω)+1) ψ by simpa using hψ).deriv'
    obtain ⟨B₀,hb₀,hB₀⟩ := exists_abs_bound_of_compact_support hψ.continuous hψC
    obtain ⟨B₁,hb₁,hB₁⟩ := exists_abs_bound_of_compact_support hψd.continuous hψC.deriv
    exact ⟨B₀,B₁,hb₀,hb₁,hB₀,hB₁⟩

theorem exists_local_ratio_cutoff {b M : ℝ} (hb : 0 < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, b ≤ x → |x| ≤ M → ψ x = 1/x) ∧
      ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ (∀ x, |ψ x| ≤ B₀) ∧ (∀ x, |deriv ψ x| ≤ B₁) := by
  obtain ⟨ψ,hψ,hC,hVal,_,hBounds⟩ := exists_local_ratio_cutoff_jet (M := M) hb
  exact ⟨ψ,hψ,hC,hVal,hBounds⟩

end YauGap.Geometry
