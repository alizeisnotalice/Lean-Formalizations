module
public import Gap.Recovery.ActualPhaseP31HessianGreen
public import Gap.Recovery.WeakPrimitiveTrace

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ}

/-- Symmetry and tangency survive the actual second-order graph closure. -/
theorem weak_round_hessian_geometry (hn : 0<n) (u : RoundDomain n) :
    ∀ᵐ x ∂round n,
      (∀ a b,⟪roundH2Hess u x a,b⟫_ℝ=⟪a,roundH2Hess u x b⟫_ℝ) ∧
      (proj x).comp (roundH2Hess u x)=roundH2Hess u x := by
  let μ:=round n
  let Adj := (ContinuousLinearMap.adjoint : End n≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
  let H : RoundDomain n→L[ℝ] Lp (End n) 2 μ:=roundH2Hess
  let S := (roundContinuousFiber (fun _ : Amb n=>Adj) continuous_const).comp H
  let T x := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n) (proj x)
  have hT : Continuous T := (ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)).continuous.comp continuous_proj
  let P := (roundContinuousFiber T hT).comp H
  have hClosed : IsClosed {z : RoundDomain n|S z=H z ∧ P z=H z} :=
    (isClosed_eq S.continuous H.continuous).inter (isClosed_eq P.continuous H.continuous)
  have he : u∈{z : RoundDomain n|S z=H z ∧ P z=H z} := by
    apply closure_minimal _ hClosed (smoothRoundH2_denseRange (round_support n) u)
    rintro z ⟨f,rfl⟩
    let F:=smoothRoundH2 μ (round_support n) f.val f.property
    change S F=H F ∧ P F=H F
    have hH := roundH2Hess_smooth_ae (τ:=μ) (hτ:=round_support n) f.property
    constructor
    · apply Lp.ext
      filter_upwards [roundContinuousFiber_ae (fun _ : Amb n=>Adj) continuous_const (H F),hH,round_support n] with x hx hy hz
      change S F x=Adj (H F x) at hx
      rw [hx,hy]
      change (hessS f.val x).adjoint=hessS f.val x
      ext1 a
      apply ext_inner_right ℝ
      intro b
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hessS_symmetric hn hz f.property a b).symm
    · apply Lp.ext
      filter_upwards [roundContinuousFiber_ae T hT (H F),hH,round_support n] with x hx hy hz
      change P F x=T x (H F x) at hx
      rw [hx,hy]
      ext1 a
      change proj x (hessS f.val x a)=hessS f.val x a
      change proj x (proj x _)=proj x _
      exact proj_idempotent hn hz _
  have hs : S u=H u := he.1
  have hp : P u=H u := he.2
  filter_upwards [roundContinuousFiber_ae (fun _ : Amb n=>Adj) continuous_const (H u),roundContinuousFiber_ae T hT (H u)] with x hx hy
  change S u x=(H u x).adjoint at hx
  change P u x=(proj x).comp (H u x) at hy
  rw [hs] at hx
  rw [hp] at hy
  refine ⟨fun a b=>?_,hy.symm⟩
  calc
    _ = ⟪(H u x).adjoint a,b⟫_ℝ := congrArg (fun J : End n=>⟪J a,b⟫_ℝ) hx
    _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The metric contraction of the genuine weak Hessian is minus the
positive graph Laplacian, and no radial component is included. -/
theorem weak_round_hessian_metric (hn : 0<n) (u : RoundDomain n) :
    ∀ᵐ x ∂round n,⟪Geometry.tensorCoordinates (roundH2Hess u x),Geometry.tensorCoordinates (proj x)⟫_ℝ=
      -roundH2D n u x := by
  filter_upwards [weak_round_hessian_geometry hn u,roundH2D_trace_ae u] with x hx hy
  rw [tensor_inner_eq_trace _ _ (proj_inner_swap x),hx.2,hy,neg_neg]

end YauGap.Recovery
