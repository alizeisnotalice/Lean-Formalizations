module

public import Gap.Recovery.WeakPositiveTraceFields
public import Gap.Angular.SobolevMultiplierLimit

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Moving Heat Limit
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

/-- The weak gradient and Hessian of the actual closed second-order
round graph give the genuine covariant tangent vector jet. -/
theorem roundH2_gradient_volumeTangentVectorHOne (hn : 0 < n) (u : RoundDomain n) :
    VolumeTangentVectorHOne (roundH2Gradient u) (fun x => Geometry.tensorCoordinates (roundH2Hess u x)) := by
  let μ := round n
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let H := (J.compLpL 2 μ).comp (roundH2Hess (τ := μ) (hτ := round_support n))
  let G := roundH2Gradient (n := n)
  have hAu : H u =ᵐ[μ] fun x => J (roundH2Hess u x) :=
    J.coeFn_compLpL (roundH2Hess u)
  have hU : MemLp (fun x => J (roundH2Hess u x)) 2 μ := (Lp.memLp (H u)).ae_eq hAu
  let lift := fun f : SmoothSphereTests n => smoothRoundH2 μ (round_support n) f.val f.property
  obtain ⟨z,hz,hL⟩ := mem_closure_iff_seq_limit.mp (smoothRoundH2_denseRange (round_support n) u)
  choose f hf using hz
  have hV : Tendsto (lift ∘ f) atTop (𝓝 u) := hL.congr fun j => (hf j).symm
  have ha (j : ℕ) : G (lift (f j)) =ᵐ[μ] gradS (f j).val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS (f j).property).continuous).coeFn_toLp
  have hb (j : ℕ) : H (lift (f j)) =ᵐ[μ] fun x => J (covD (gradS (f j).val) x) := by
    refine (J.coeFn_compLpL (roundH2Hess (lift (f j)))).trans ?_
    exact (roundH2Hess_smooth_ae (f j).property).mono fun x hx => congrArg J hx
  refine ⟨Lp.memLp _,hU,(fun j => gradS (f j).val),(fun j => contDiff_gradS (f j).property),
    (fun j x hx => proj_tangent hn hx _),?_,?_⟩
  · exact roundLp_sq_error_of_limit (G.continuous.continuousAt.tendsto.comp hV) ha (Filter.EventuallyEq.rfl)
  · exact roundLp_sq_error_of_limit (H.continuous.continuousAt.tendsto.comp hV) hb hAu

end YauGap.Recovery
