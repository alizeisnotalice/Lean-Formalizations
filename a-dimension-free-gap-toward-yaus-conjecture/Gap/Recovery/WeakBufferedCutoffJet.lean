module

public import Gap.Recovery.DetectorBufferedCutoff
public import Gap.Angular.WeakSmoothComposition
public import Gap.Angular.WeakHOneProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Heat Endpoint Selection Moving
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

def detectorCutoffProfile (d z : ℝ) : ℝ := Real.smoothTransition (4*z-d)

theorem detectorCutoffProfile_smooth (d : ℝ) : ContDiff ℝ ∞ (detectorCutoffProfile d) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem detectorCutoffProfile_derivative_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d z, |deriv (detectorCutoffProfile d) z| ≤ K := by
  obtain ⟨L,hL⟩ := smoothTransition_lipschitz
  refine ⟨4*(L:ℝ),by positivity,?_⟩
  intro d z
  have hLin : HasDerivAt (fun w => 4*w-d) 4 z := by
    simpa [mul_comm] using (((hasDerivAt_id z).const_mul (4:ℝ)).sub_const d)
  have hStep : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hEq := ((hStep.differentiable (by simp) (4*z-d)).hasDerivAt.comp z hLin).deriv
  change deriv (detectorCutoffProfile d) z = _ at hEq
  rw [hEq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hL) (by norm_num)

/-- The exact buffered profile retains its first physical Sobolev
derivative on the unit range of the input cutoff. -/
theorem detectorBufferedCutoff_weak_jet (d : ℝ)
    {ψ : Amb n → ℝ} {dψ : Amb n → Amb n} (hψ : VolumeHOne ψ dψ)
    (hBox : ∀ᵐ x ∂round n, ψ x ∈ Icc (0:ℝ) 1) :
    VolumeHOne (detectorBufferedCutoff d ψ) (fun x => deriv (detectorCutoffProfile d) (ψ x) • dψ x) := by
  let F := detectorCutoffProfile d
  let Q := fun z : ℝ => Real.smoothTransition (z+2)*Real.smoothTransition (3-z)
  let U : ℝ → ℝ := fun z => F z*Q z
  have hQ : ContDiff ℝ ∞ Q := (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hU : ContDiff ℝ ∞ U := (detectorCutoffProfile_smooth d).mul hQ
  have hUc : HasCompactSupport U := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 3))
    intro z hz
    by_cases hl : z < -2
    · have he : z+2 ≤ 0 := by linarith only [hl]
      simp only [U,Q,Real.smoothTransition.zero_of_nonpos he,zero_mul,mul_zero]
    · have hr : 3 < z := by
        by_contra! hle
        exact hz ⟨le_of_not_gt hl,hle⟩
      have he : 3-z ≤ 0 := by linarith only [hr]
      simp only [U,Q,Real.smoothTransition.zero_of_nonpos he,mul_zero]
  have hEq (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : U =ᶠ[𝓝 z] F := by
    have hz₀ : 0 ≤ z := hz.1
    have hz₁ : z ≤ 1 := hz.2
    have hL : ∀ᶠ w in 𝓝 z, (-1:ℝ) < w  := lt_mem_nhds ((by norm_num : (-1:ℝ) < 0).trans_le hz₀)
    have hR : ∀ᶠ w in 𝓝 z, w < (2:ℝ)  := gt_mem_nhds (hz₁.trans_lt (by norm_num))
    filter_upwards [hL,hR] with w hw₁ hw₂
    have h₁ : 1 ≤ w+2 := by linarith only [hw₁]
    have h₂ : 1 ≤ 3-w := by linarith only [hw₂]
    simp only [U,Q,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂,mul_one]
  refine volumeHOne_congr_ae (volumeHOne_comp_smooth_compact hψ hU hUc)
    (hBox.mono fun x hx => (hEq (ψ x) hx).eq_of_nhds) ?_
  exact hBox.mono fun x hx => congrArg (fun a : ℝ => a • dψ x) (hEq (ψ x) hx).deriv_eq

end YauGap.Recovery
