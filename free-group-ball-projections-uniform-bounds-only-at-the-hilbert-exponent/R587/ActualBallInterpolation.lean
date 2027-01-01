module
public import R587.ActualBallCLM
public import R587.ActualTraceInterpolation
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
set_option maxHeartbeats 2000000

/-- Exact interpolation with Hilbert endpoint, not just monotonicity of
norms across different tracial exponents. -/
theorem ordinaryBounds_interpolation {r N:ℕ}{p₀ p₁ p t C₀ C₁:ℝ}
    (hp₀:1<p₀)(hp₁:1<p₁)(hp:1<p)(ht:t∈Set.Ioo (0:ℝ) 1)(hpt:(1-t)/p₀+t/p₁=1/p)
    (hC₀:C₀∈ballOrdinaryBounds r N p₀)(hC₁:C₁∈ballOrdinaryBounds r N p₁):
    C₀^(1-t)*C₁^t∈ballOrdinaryBounds r N p:=by
  refine ⟨mul_nonneg (Real.rpow_nonneg hC₀.1 _) (Real.rpow_nonneg hC₁.1 _),?_⟩
  intro X hX
  let Y:GroupVNType (RankFree r):=⟨X,hX⟩
  have H₀:∀Z:GroupVNType (RankFree r),freeTracialNorm groupVNComplexTrace.realTrace (ballVNCLM r N Z) p₀≤C₀*freeTracialNorm groupVNComplexTrace.realTrace Z p₀:=by
    intro Z
    rw [ballVNCLM_apply]
    have H:=hC₀.2 (Z:GroupOp (RankFree r)) Z.property
    change groupTracialLp p₀ (ballVN r N Z:GroupOp (RankFree r))≤C₀*groupTracialLp p₀ (Z:GroupOp (RankFree r)) at H
    rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p₀),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p₀)] at H
  have H₁:∀Z:GroupVNType (RankFree r),freeTracialNorm groupVNComplexTrace.realTrace (ballVNCLM r N Z) p₁≤C₁*freeTracialNorm groupVNComplexTrace.realTrace Z p₁:=by
    intro Z
    rw [ballVNCLM_apply]
    have H:=hC₁.2 (Z:GroupOp (RankFree r)) Z.property
    change groupTracialLp p₁ (ballVN r N Z:GroupOp (RankFree r))≤C₁*groupTracialLp p₁ (Z:GroupOp (RankFree r)) at H
    rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p₁),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p₁)] at H
  have H:=actual_tracial_interpolation groupVNComplexTrace (ballVNCLM r N) hp₀ hp₁ hp ht hpt hC₀.1 hC₁.1 H₀ H₁ Y
  rw [ballVNCLM_apply] at H
  change groupTracialLp p (ballVN r N Y:GroupOp (RankFree r))≤_*groupTracialLp p (Y:GroupOp (RankFree r))
  rwa [ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p),ordinaryGroupLp_eq_tracialNorm _ (by linarith:0<p)]

theorem amplifiedBounds_interpolation {r N:ℕ}{p₀ p₁ p t C₀ C₁:ℝ}
    (hp₀:1<p₀)(hp₁:1<p₁)(hp:1<p)(ht:t∈Set.Ioo (0:ℝ) 1)(hpt:(1-t)/p₀+t/p₁=1/p)
    (hC₀:C₀∈ballAmplifiedBounds r N p₀)(hC₁:C₁∈ballAmplifiedBounds r N p₁):
    C₀^(1-t)*C₁^t∈ballAmplifiedBounds r N p:=by
  refine ⟨mul_nonneg (Real.rpow_nonneg hC₀.1 _) (Real.rpow_nonneg hC₁.1 _),?_⟩
  intro k hk X hX
  let Y:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)):=ofMatrix (fun i j=>⟨X i j,hX i j⟩)
  let τ:=matrixTracialState (groupVNComplexTrace (Γ:=RankFree r)) hk
  have H₀:∀Z:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)),freeTracialNorm τ.realTrace (ballMatrixCLM r N k Z) p₀≤C₀*freeTracialNorm τ.realTrace Z p₀:=by
    intro Z
    have H:=hC₀.2 k hk (ampEntries Z) (fun i j=>(Z i j).property)
    rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<p₀),ampTraceHom_Lp hk _ (by linarith:0<p₀)] at H
    exact H
  have H₁:∀Z:CStarMatrix (Fin k) (Fin k) (GroupVNType (RankFree r)),freeTracialNorm τ.realTrace (ballMatrixCLM r N k Z) p₁≤C₁*freeTracialNorm τ.realTrace Z p₁:=by
    intro Z
    have H:=hC₁.2 k hk (ampEntries Z) (fun i j=>(Z i j).property)
    rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<p₁),ampTraceHom_Lp hk _ (by linarith:0<p₁)] at H
    exact H
  have H:=actual_tracial_interpolation τ (ballMatrixCLM r N k) hp₀ hp₁ hp ht hpt hC₀.1 hC₁.1 H₀ H₁ Y
  change ampTracialLp p (actualAmplifiedBallProjection r N k (ampEntries Y))≤_*ampTracialLp p (ampEntries Y)
  rw [←ampEntries_ballMatrix,ampTraceHom_Lp hk _ (by linarith:0<p),ampTraceHom_Lp hk _ (by linarith:0<p)]
  exact H
end R587
