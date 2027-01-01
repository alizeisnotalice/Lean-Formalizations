module
public import Gap.Recovery.ActualPhaseP31HessianGreen

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 1600000 in
/-- Exact weighted Hessian pairing with the genuine bounded weak
marker; the transported symmetric tensor may be any smooth tensor. -/
theorem weak_round_hessian_tensor_multiplier_green (hn : 0<n)
    (u : RoundDomain n) {B : ℝ} (hB : 0≤B)
    (hu : ∀ᵐ x ∂round n,|roundH2Value u x|≤B)
    {T : Amb n→End n} (hT : IsRoundSymmetricTensor T) :
    (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
      -(∫ x,roundH2Value u x*⟪divTensor T x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫ x,⟪T x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n := by
  let μ:=round n
  let hS := memLp_roundSupport (round_support n) ((tensorCoordinatesCLM n).continuous.comp hT.smooth.continuous)
  let hR := memLp_roundSupport (round_support n) (contDiff_divTensor hT.smooth).continuous
  let S := hS.toLp (fun x=>Geometry.tensorCoordinates (T x))
  let R := hR.toLp (divTensor T)
  let P := roundContinuousFiber T hT.smooth.continuous
  let H := roundHessCoordinateLp n
  let G : RoundDomain n→L[ℝ] Lp (Amb n) 2 μ:=roundH2Gradient
  obtain ⟨f,g,hf,hg,hBounds,hULim,hVLim,hUPoint,hVPoint⟩ := bounded_round_heat_graph_joint_approximation hn u u hu hu
  let U j:=smoothRoundH2 μ (round_support n) (f j) (hf j)
  have hUF (j : ℕ) : roundH2Value (U j)=ᵐ[μ] f j :=
    (memLp_roundSupport (round_support n) (hf j).continuous).coeFn_toLp
  have hUB (j : ℕ) : ∀ᵐ x ∂μ,|roundH2Value (U j) x|≤B := by
    filter_upwards [hUF j,round_support n] with x hx hy
    rw [hx]
    exact (hBounds j x hy).1
  have hUP : ∀ᵐ x ∂μ,Tendsto (fun j=>roundH2Value (U j) x) atTop (𝓝 (roundH2Value u x)) := by
    filter_upwards [hUPoint,ae_all_iff.mpr hUF] with x hx hy
    exact hx.congr fun j=>(hy j).symm
  let a j := boundedRoundProduct (roundH2Value (U j)) (Lp.aestronglyMeasurable _) (hUB j) (H (U j))
  let b j := boundedRoundProduct (roundH2Value (U j)) (Lp.aestronglyMeasurable _) (hUB j) (G (U j))
  let a₀ := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (H u)
  let b₀ := boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (G u)
  have hAL : Tendsto a atTop (𝓝 a₀) := bounded_round_product_tendsto hB
    (fun _=>Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hUB hu hUP ((H.continuous.tendsto u).comp hULim)
  have hBL : Tendsto b atTop (𝓝 b₀) := bounded_round_product_tendsto hB
    (fun _=>Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hUB hu hUP ((G.continuous.tendsto u).comp hULim)
  have hGL := (G.continuous.tendsto u).comp hULim
  have hPair (z : RoundDomain n) (hz : ∀ᵐ x ∂μ,|roundH2Value z x|≤B) :
      ⟪S,boundedRoundProduct (roundH2Value z) (Lp.aestronglyMeasurable _) hz (H z)⟫_ℝ=
        ∫ x,roundH2Value z x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (roundH2Hess z x)⟫_ℝ∂μ := by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [hS.coeFn_toLp,boundedRoundProduct_ae _ _ hz (H z),roundHessCoordinateLp_ae z] with x hx hy hz'
    change S x=Geometry.tensorCoordinates (T x) at hx
    rw [hx,hy,hz',real_inner_smul_right]
  have hDiv (z : RoundDomain n) (hz : ∀ᵐ x ∂μ,|roundH2Value z x|≤B) :
      ⟪R,boundedRoundProduct (roundH2Value z) (Lp.aestronglyMeasurable _) hz (G z)⟫_ℝ=
        ∫ x,roundH2Value z x*⟪divTensor T x,G z x⟫_ℝ∂μ := by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [hR.coeFn_toLp,boundedRoundProduct_ae _ _ hz (G z)] with x hx hy
    change R x=divTensor T x at hx
    rw [hx,hy,real_inner_smul_right]
  have hPQ (z : RoundDomain n) : ⟪P (G z),G z⟫_ℝ=∫ x,⟪T x (G z x),G z x⟫_ℝ∂μ := by
    rw [L2.inner_def];apply integral_congr_ae
    filter_upwards [roundContinuousFiber_ae T hT.smooth.continuous (G z)] with x hx
    rw [hx]
  have hEach (j : ℕ) : ⟪S,a j⟫_ℝ= -⟪R,b j⟫_ℝ-⟪P (G (U j)),G (U j)⟫_ℝ := by
    rw [show a j=boundedRoundProduct (roundH2Value (U j)) (Lp.aestronglyMeasurable _) (hUB j) (H (U j)) from rfl,
      show b j=boundedRoundProduct (roundH2Value (U j)) (Lp.aestronglyMeasurable _) (hUB j) (G (U j)) from rfl,
      hPair,hDiv,hPQ]
    have hG : G (U j)=ᵐ[μ] gradS (f j) :=
      (memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous).coeFn_toLp
    have hH := roundH2Hess_smooth_ae (τ:=μ) (hτ:=round_support n) (hf j)
    have A : (∫ x,roundH2Value (U j) x*⟪Geometry.tensorCoordinates (T x),
        Geometry.tensorCoordinates (roundH2Hess (U j) x)⟫_ℝ∂μ)=
        ∫ x,f j x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (hessS (f j) x)⟫_ℝ∂μ := by
      apply integral_congr_ae
      filter_upwards [hUF j,hH] with x hx hy
      rw [hx,hy]
    have C : (∫ x,roundH2Value (U j) x*⟪divTensor T x,G (U j) x⟫_ℝ∂μ)=
      ∫ x,f j x*⟪divTensor T x,gradS (f j) x⟫_ℝ∂μ := by
      apply integral_congr_ae
      filter_upwards [hUF j,hG] with x hx hy
      rw [hx,hy]
    have D : (∫ x,⟪T x (G (U j) x),G (U j) x⟫_ℝ∂μ)=∫ x,⟪T x (gradS (f j) x),gradS (f j) x⟫_ℝ∂μ := by
      apply integral_congr_ae
      filter_upwards [hG] with x hx
      rw [hx]
    rw [A,C,D]
    let v:=f j
    let dv:=gradS v
    let Y x:=v x • dv x
    have hY : ContDiff ℝ ∞ Y := (hf j).smul (contDiff_gradS (hf j))
    have hYT : ∀ x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0 := by
      intro x hx
      rw [real_inner_smul_left,show ⟪dv x,x⟫_ℝ=0 from proj_tangent hn hx _,mul_zero]
    have hGreen:=divTensor_green hn hT.smooth hY hYT hT.tangent hT.radial hT.symmetric
    have hE : (∫ x,⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (covD Y x)⟫_ℝ∂μ)=
       (∫ x,v x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (hessS v x)⟫_ℝ∂μ)+
       ∫ x,⟪T x (dv x),dv x⟫_ℝ∂μ := by
      have hI : Integrable (fun x=>v x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (hessS v x)⟫_ℝ) μ := round_integrable_of_continuous ((hf j).continuous.mul
        (((tensorCoordinatesCLM n).continuous.comp hT.smooth.continuous).inner
          ((tensorCoordinatesCLM n).continuous.comp (contDiff_covD (contDiff_gradS (hf j))).continuous)))
      have hJ : Integrable (fun x=>⟪T x (dv x),dv x⟫_ℝ) μ := round_integrable_of_continuous ((hT.smooth.continuous.clm_apply
        (contDiff_gradS (hf j)).continuous).inner (contDiff_gradS (hf j)).continuous)
      rw [←integral_add hI hJ];apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [covD_scalar_mul_tangent (hf j) (contDiff_gradS (hf j)) (proj_tangent hn hx _),
        map_add,map_smul,inner_add_right,real_inner_smul_right]
      change v x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (hessS v x)⟫_ℝ+
        ⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates ((innerSL ℝ (dv x)).smulRight (dv x))⟫_ℝ=_
      rw [real_inner_comm (Geometry.tensorCoordinates ((innerSL ℝ (dv x)).smulRight (dv x))) (Geometry.tensorCoordinates (T x)),pair_round_rankOne _ _ _ (hT.symmetric x hx)]
      change _+⟪dv x,T x (dv x)⟫_ℝ=_
      rw [real_inner_comm (dv x) (T x (dv x))]
    have hD : (∫ x,⟪divTensor T x,Y x⟫_ℝ∂μ)=∫ x,v x*⟪divTensor T x,dv x⟫_ℝ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _=>real_inner_smul_right _ _ _)
    rw [hE,hD] at hGreen
    dsimp only [dv,v] at hGreen
    linarith only [hGreen]
  have hLim := tendsto_nhds_unique ((tendsto_const_nhds (x:=S)).inner (𝕜:=ℝ) hAL)
    (((((tendsto_const_nhds (x:=R)).inner (𝕜:=ℝ) hBL).neg).sub
      (((P.continuous.tendsto (G u)).comp hGL).inner (𝕜:=ℝ) hGL)).congr fun j=>(hEach j).symm)
  change ⟪S,a₀⟫_ℝ= -⟪R,b₀⟫_ℝ-⟪P (G u),G u⟫_ℝ at hLim
  rw [show a₀=boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (H u) from rfl,
    show b₀=boundedRoundProduct (roundH2Value u) (Lp.aestronglyMeasurable _) hu (G u) from rfl,hPair,hDiv,hPQ] at hLim
  exact hLim

end YauGap.Recovery
