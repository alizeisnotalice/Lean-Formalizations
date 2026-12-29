module
public import R532.ActualFractionalPhase
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualContinuous_norm_bound {a b:ℝ}(hab:a≤b)(f:ℝ→ℂ)(hf:Continuous f):
    ∃M:ℝ,0≤M∧∀x∈Icc a b,‖f x‖≤M:=by
  obtain ⟨x,hx,hMax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.norm.continuousOn
  exact ⟨‖f x‖,norm_nonneg _,fun y hy=>hMax hy⟩

/-- Actual smooth compact-away-boundary amplitude. Its first and
second derivatives are the genuine scalar derivatives; an arbitrary
finite bound is obtained on the compact annulus, not postulated. -/
theorem actualAnnulusAmplitude_of_smooth {a b:ℝ}(hab:a≤b)(A:ℝ→ℂ)(hA:ContDiff ℝ ∞ A)
    (ha:a∉tsupport A)(hb:b∉tsupport A):
    ∃Q:ActualAnnulusAmplitude a b,Q.A=A∧Q.dA=deriv A∧Q.ddA=deriv (deriv A):=by
  have hD:ContDiff ℝ ∞ (deriv A):=(contDiff_infty_iff_deriv.mp hA).2
  have hDD:ContDiff ℝ ∞ (deriv (deriv A)):=(contDiff_infty_iff_deriv.mp hD).2
  obtain ⟨M₀,hM₀,h₀⟩:=actualContinuous_norm_bound hab A hA.continuous
  obtain ⟨M₁,hM₁,h₁⟩:=actualContinuous_norm_bound hab (deriv A) hD.continuous
  obtain ⟨M₂,hM₂,h₂⟩:=actualContinuous_norm_bound hab (deriv (deriv A)) hDD.continuous
  refine ⟨{
    A:=A,dA:=deriv A,ddA:=deriv (deriv A),M:=M₀+M₁+M₂,
    hM:=by positivity,
    hA:=hA.continuous.continuousOn,hdA:=hD.continuous.continuousOn,hddA:=hDD.continuous.continuousOn,
    hDA:=fun x hx=>(hA.differentiable (by simp) x).hasDerivAt,
    hdDA:=fun x hx=>(hD.differentiable (by simp) x).hasDerivAt,
    hAa:=notMem_support.mp (fun H=>ha (subset_closure H)),
    hAb:=notMem_support.mp (fun H=>hb (subset_closure H)),
    hdAa:=deriv_of_notMem_tsupport ha,
    hdAb:=deriv_of_notMem_tsupport hb,
    hNorm:=fun x hx=>⟨(h₀ x hx).trans (by linarith),(h₁ x hx).trans (by linarith),(h₂ x hx).trans (by linarith)⟩
    },rfl,rfl,rfl⟩

end
end R532
