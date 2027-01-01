module
public import Gap.Recovery.ActualPhaseOscillatingRatio

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Geometry Endpoint
open scoped ContDiff
set_option maxHeartbeats 1500000

/-- Fixed reciprocal cutoff and all bounded derivatives used in the true
phase derivative split. Only the small remainder constants depend on φ'. -/
theorem phase_oscillating_reciprocal_bounds {φ : ℝ→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφB : ∀ v,|φ v|≤1) {N M : ℝ} (hN : 0≤N) (hM : 0≤M)
    (hφD : ∀ v,|deriv φ v|≤N) (hφDD : ∀ v,|deriv (deriv φ) v|≤M) :
    ∃ ψ : ℝ→ℝ,ContDiff ℝ ∞ ψ ∧
      (∀ v,1/4≤v→|v|≤3→ψ v=1/v) ∧
      (∀ v,1/4<v→|v|≤3→deriv ψ v=-(v^2)⁻¹) ∧
      ∃ A B : ℝ,0≤A ∧ 0≤B ∧
      (∀ v,|(φ*ψ) v|≤A) ∧ (∀ v,|deriv (φ*ψ) v|≤B) ∧
      ContDiff ℝ ∞ (deriv φ-φ*ψ) ∧
      (∀ v,|(deriv φ-φ*ψ) v|≤N+A) ∧
      (∀ v,|deriv (deriv φ-φ*ψ) v|≤M+B) := by
  obtain ⟨ψ,hψ,_,hv,hd,A,B,hA,hB,hAB,hBB⟩ := exists_local_ratio_cutoff_jet (M:=3)
    (show (0:ℝ)<1/4 by norm_num)
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ ((∞:ℕ∞ω)+1) φ by simpa using hφ).deriv'
  have hA' (v : ℝ) : |(φ*ψ) v|≤A := by
    change |φ v*ψ v|≤A
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hAB v) (abs_nonneg _)).trans
      (mul_le_of_le_one_left hA (hφB v))
  have hD' (v : ℝ) : |deriv (φ*ψ) v|≤N*A+B := by
    rw [deriv_mul (hφ.differentiable (by simp) v) (hψ.differentiable (by simp) v)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hφD v) (hAB v) (abs_nonneg _) hN)
      ((mul_le_mul_of_nonneg_left (hBB v) (abs_nonneg _)).trans
        (mul_le_of_le_one_left hB (hφB v)))
  refine ⟨ψ,hψ,hv,hd,A,N*A+B,hA,by positivity,hA',hD',hφ'.sub (hφ.mul hψ),?_,?_⟩
  · intro v
    change |deriv φ v-(φ*ψ) v|≤_
    exact (show |deriv φ v-(φ*ψ) v|≤|deriv φ v|+|(φ*ψ) v| by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (deriv φ v) (-(φ*ψ) v)).trans
      (add_le_add (hφD v) (hA' v))
  · intro v
    have hψ' : DifferentiableAt ℝ (φ*ψ) v := (hφ.mul hψ).differentiable (by simp) v
    rw [deriv_sub (hφ'.differentiable (by simp) v) hψ']
    have hSub : |deriv (deriv φ) v-deriv (φ*ψ) v|≤
        |deriv (deriv φ) v|+|deriv (φ*ψ) v| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (deriv (deriv φ) v) (-(deriv (φ*ψ) v))
    exact hSub.trans (add_le_add (hφDD v) (hD' v))
end YauGap.Recovery
