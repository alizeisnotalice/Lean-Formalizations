module
public import Gap.Recovery.ActualPhaseP31AntisymmetricCurrent
public import Gap.Endpoint.WeakGraphCurrent

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ e : Amb n→ℝ} {A : Amb n→End n} {de : Amb n→Amb n}

/-- Weak Hessian Green identity for an actual H¹ scalar charge and
an arbitrary physical closed graph response. -/
theorem weak_round_hessian_stress_green (hn : 0<n) (h : SmoothPair ρ A)
    (u : RoundDomain n) (he : VolumeHOne e de) :
    let q := (memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable he.1
      (norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn).choose_spec).toLp (fun x=>ρ x • e x)
    let T := roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous h.2.1.continuous) q
    let R := roundContinuousFiber (fun x=>ρ x • A x) (h.1.continuous.smul h.2.1.continuous)
      (he.2.1.toLp de)
    ⟪T,roundHessCoordinateLp n u⟫_ℝ= -⟪R,roundH2Gradient u⟫_ℝ := by
  let μ:=round n
  let hq := memLp_round_bdd_smul h.1.continuous.aestronglyMeasurable he.1
      (norm_ae_bounded_round (round_support n) h.1.continuous.continuousOn).choose_spec
  let q := hq.toLp (fun x=>ρ x • e x)
  let T:=roundContinuousFiber (skewStressColumn A) (skewStressColumn_continuous h.2.1.continuous) q
  let R:=roundContinuousFiber (fun x=>ρ x • A x) (h.1.continuous.smul h.2.1.continuous) (he.2.1.toLp de)
  let H:=roundHessCoordinateLp n
  let G:RoundDomain n→L[ℝ] Lp (Amb n) 2 μ:=roundH2Gradient
  have hq' : q=ᵐ[μ] fun x=>ρ x*e x := hq.coeFn_toLp
  have hT : T=ᵐ[μ] fun x=>(ρ x*e x) • Geometry.tensorCoordinates (A x) := by
    filter_upwards [hq',roundContinuousFiber_ae _ (skewStressColumn_continuous h.2.1.continuous) q] with x hx hy
    rw [hy,hx];rfl
  have hR : R=ᵐ[μ] fun x=>ρ x • A x (de x) := by
    filter_upwards [roundContinuousFiber_ae _ (h.1.continuous.smul h.2.1.continuous) (he.2.1.toLp de),
      he.2.1.coeFn_toLp] with x hx hy
    rw [show R x=(ρ x • A x) ((he.2.1.toLp de) x) from hx,show (he.2.1.toLp de) x=de x from hy]
    rfl
  let E : Set (RoundDomain n):={z|⟪T,H z⟫_ℝ= -⟪R,G z⟫_ℝ}
  have hC : IsClosed E := isClosed_eq (continuous_const.inner H.continuous) (continuous_const.inner G.continuous).neg
  change u∈E
  apply closure_minimal _ hC (smoothRoundH2_denseRange (round_support n) u)
  rintro z ⟨f,rfl⟩
  let F := smoothRoundH2 μ (round_support n) f.val f.property
  have hH : H F=ᵐ[μ] fun x=>Geometry.tensorCoordinates (hessS f.val x) := by
    filter_upwards [roundHessCoordinateLp_ae F,roundH2Hess_smooth_ae f.property] with x hx hy
    rw [hx,hy]
  have hG : G F=ᵐ[μ] gradS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS f.property).continuous).coeFn_toLp
  have hL : ⟪T,H F⟫_ℝ=∫ x,e x*(ρ x*stressDivTest A (gradS f.val) x)∂μ := by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [hT,hH,round_support n] with x hx hy hS
    rw [hx,hy,real_inner_smul_left]
    change ρ x*e x*⟪Geometry.tensorCoordinates (A x),Geometry.tensorCoordinates (covD (gradS f.val) x)⟫_ℝ=_
    rw [tensorPair_round_stressDiv (h.2.2.2 x hS).2.1]
    ring
  have hP : ⟪R,G F⟫_ℝ=∫ x,⟪de x,ρ x • A x (gradS f.val x)⟫_ℝ∂μ := by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [hR,hG,round_support n] with x hx hy hz
    rw [hx,hy,real_inner_smul_left,real_inner_smul_right,(h.2.2.2 x hz).2.1.2.1]
  change ⟪T,H F⟫_ℝ=-⟪R,G F⟫_ℝ
  rw [hL,hP]
  exact eq_neg_of_add_eq_zero_left (weak_round_stress_test hn h he (contDiff_gradS f.property) (fun x hx=>proj_tangent hn hx _))

end YauGap.Recovery
