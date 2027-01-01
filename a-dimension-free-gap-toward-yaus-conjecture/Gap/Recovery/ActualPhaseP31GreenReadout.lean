module
public import Gap.Recovery.ActualPhaseP31HessianGreen
public import Gap.Recovery.ActualPhaseP31TensorGreen
public import Gap.Recovery.ActualPhaseLocalizedResidualSupport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ e : Amb n→ℝ} {A : Amb n→End n} {de : Amb n→Amb n}

theorem weak_round_hessian_stress_integral (hn : 0<n) (h : SmoothPair ρ A)
    (u : RoundDomain n) (he : VolumeHOne e de) :
    (∫ x,⟪Geometry.tensorCoordinates ((ρ x*e x) • A x),
      Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
      -(∫ x,⟪ρ x • A x (de x),roundH2Gradient u x⟫_ℝ∂round n) := by
  let μ:=round n
  let hq := memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable he.1
      (norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn).choose_spec
  let q := hq.toLp (fun x=>ρ x • e x)
  let T:=roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous h.2.1.continuous) q
  let R:=roundContinuousFiber (fun x=>ρ x • A x) (h.1.continuous.smul h.2.1.continuous) (he.2.1.toLp de)
  have hq' : q=ᵐ[μ] fun x=>ρ x*e x := hq.coeFn_toLp
  have hT : T=ᵐ[μ] fun x=>Geometry.tensorCoordinates ((ρ x*e x) • A x) := by
    filter_upwards [hq',roundContinuousFiber_ae _ (skewStressColumn_continuous h.2.1.continuous) q] with x hx hy
    rw [hy,hx,map_smul];rfl
  have hR : R=ᵐ[μ] fun x=>ρ x • A x (de x) := by
    filter_upwards [roundContinuousFiber_ae _ (h.1.continuous.smul h.2.1.continuous) (he.2.1.toLp de),
      he.2.1.coeFn_toLp] with x hx hy
    rw [show R x=(ρ x • A x) ((he.2.1.toLp de) x) from hx,show (he.2.1.toLp de) x=de x from hy];rfl
  have hE := weak_round_hessian_stress_green hn h u he
  change ⟪T,roundHessCoordinateLp n u⟫_ℝ= -⟪R,roundH2Gradient u⟫_ℝ at hE
  rw [L2.inner_def (f:=T),L2.inner_def (f:=R)] at hE
  have hL : (∫ x,⟪T x,roundHessCoordinateLp n u x⟫_ℝ∂μ)=∫ x,⟪Geometry.tensorCoordinates ((ρ x*e x) • A x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂μ := by
    apply integral_congr_ae;filter_upwards [hT,roundHessCoordinateLp_ae u] with x hx hy
    rw [hx,hy]
  have hQ : (∫ x,⟪R x,roundH2Gradient u x⟫_ℝ∂μ)=∫ x,⟪ρ x • A x (de x),roundH2Gradient u x⟫_ℝ∂μ := by
    apply integral_congr_ae;filter_upwards [hR] with x hx
    rw [hx]
  rw [hL,hQ] at hE
  exact hE

theorem phase_memLp_inner_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : Amb n→E} (hu : MemLp u 2 (round n)) (hv : MemLp v 2 (round n)) :
    Integrable (fun x=>⟪u x,v x⟫_ℝ) (round n) := by
  apply (L2.integrable_inner (𝕜:=ℝ) (hu.toLp u) (hv.toLp v)).congr
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem phase_memLp_fiber {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Amb n→E} (hu : MemLp u 2 (round n))
    {T : Amb n→E→L[ℝ] F} (hT : Continuous T) :
    MemLp (fun x=>T x (u x)) 2 (round n) := by
  let q:=roundContinuousFiber T hT (hu.toLp u)
  have hq : q=ᵐ[round n] fun x=>T x (u x) := by
    filter_upwards [roundContinuousFiber_ae T hT (hu.toLp u),hu.coeFn_toLp] with x hx hy
    rw [hx,hy]
  exact (Lp.memLp q).ae_eq hq

end YauGap.Recovery
