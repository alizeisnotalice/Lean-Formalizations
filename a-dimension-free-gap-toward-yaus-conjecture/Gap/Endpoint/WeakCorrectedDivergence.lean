module

public import Gap.Endpoint.WeakCorrectedTensor
public import Gap.Geometry.CorrectedDivergence
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {ρ e : Amb n → ℝ} {A : Amb n → End n}

/-- The true corrected divergence on the physical (H^2) graph,
paired against a smooth tangent vector field. This formulation needs
only the volume (L^2) charge of the graph element. -/
theorem round_graph_corrected_divergence_load (hn : 0 < n) (h : SmoothPair ρ A)
    (s : ℝ) (y : RoundDomain n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    let T x := Geometry.tensorCoordinates (covD Y x)
    (∫ x, ⟪roundGraphCorrectedTensor A h.2.1.continuous s y x,T x⟫_ℝ ∂round n) =
      -(s*∫ x,⟪roundH2Gradient y x,Y x⟫_ℝ ∂round n) -
      s*(∫ x,roundH2D n y x*stressDivTest A Y x ∂round n) := by
  let μ := round n
  let T x := Geometry.tensorCoordinates (covD Y x)
  let D := stressDivTest A Y
  have hT : Continuous T := (tensorCoordinatesCLM n).continuous.comp (contDiff_covD hY).continuous
  have hD : Continuous D := by
    change Continuous (fun x => LinearMap.trace ℝ (Amb n) ((A x).comp (fderiv ℝ Y x)).toLinearMap)
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp (h.2.1.continuous.clm_comp (hY.continuous_fderiv (by simp)))
  let TL := (memLp_roundSupport (round_support n) hT).toLp T
  let YL := (memLp_roundSupport (round_support n) hY.continuous).toLp Y
  let DL := (memLp_roundSupport (round_support n) hD).toLp D
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s
  have hZ (u : RoundDomain n) : ⟪Z u,TL⟫_ℝ = ∫ x,⟪Z u x,T x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun x hx =>
      congrArg (fun v : TensorCoordinates n => ⟪Z u x,v⟫_ℝ) (show TL x=T x from hx))
  have hG (u : RoundDomain n) : ⟪roundH2Gradient u,YL⟫_ℝ = ∫ x,⟪roundH2Gradient u x,Y x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun x hx =>
      congrArg (fun v : Amb n => ⟪roundH2Gradient u x,v⟫_ℝ) (show YL x=Y x from hx))
  have hL (u : RoundDomain n) : ⟪roundH2D n u,DL⟫_ℝ = ∫ x,roundH2D n u x*D x ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun x hx => by
      change DL x*roundH2D n u x = _
      rw [show DL x=D x from hx,mul_comm])
  change (∫ x, ⟪Z y x,T x⟫_ℝ ∂μ) =
    -(s*∫ x,⟪roundH2Gradient y x,Y x⟫_ℝ ∂μ) -
      s*(∫ x,roundH2D n y x*D x ∂μ)
  rw [← hZ,← hG,← hL]
  let P : Set (RoundDomain n) := {u | ⟪Z u,TL⟫_ℝ =
    -(s*⟪roundH2Gradient u,YL⟫_ℝ)-s*⟪roundH2D n u,DL⟫_ℝ}
  have hClosed : IsClosed P := isClosed_eq (Z.continuous.inner continuous_const)
    ((((roundH2Gradient.continuous.inner continuous_const).const_mul s).neg).sub
      (( (roundH2D n).continuous.inner continuous_const).const_mul s))
  change y ∈ P
  apply closure_minimal _ hClosed (smoothRoundH2_denseRange (round_support n) y)
  rintro _ ⟨f,rfl⟩
  let hf := Limit.SmoothSphereTests.smooth f
  let u := smoothRoundH2 (round n) (round_support n) f.val hf
  have hBoch := round_mixed_bochner hn hf hY hTan
  have hD' : roundH2D n u =ᵐ[μ] fun x => -lapS f.val x := roundH2D_smooth_ae hf
  have hH : roundH2Hess u =ᵐ[μ] hessS f.val := roundH2Hess_smooth_ae hf
  have hG' : roundH2Gradient u =ᵐ[μ] gradS f.val :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hf).continuous).coeFn_toLp
  have hZ' : ∀ᵐ x ∂μ, ⟪Z u x,T x⟫_ℝ =
      s*(⟪Geometry.tensorCoordinates (hessS f.val x),T x⟫_ℝ -
        lapS f.val x*divS Y x) + s*lapS f.val x*D x := by
    filter_upwards [roundGraphCorrectedTensor_ae h.2.1.continuous s u,hD',hH,round_support n]
      with x hz hd hh hx
    have hAx := (h.2.2.2 x hx).2.1
    rw [hz,hd,hh]
    have hProj : ⟪T x,Geometry.tensorCoordinates (proj x)⟫_ℝ = divS Y x := by
      unfold T
      rw [tensor_inner_eq_trace _ _ (proj_inner_swap x)]
      have hP : (proj x).comp (proj x) = proj x := ContinuousLinearMap.ext (proj_idempotent hn hx)
      simp only [covD, divS, ← ContinuousLinearMap.comp_assoc _ (proj x), hP]
    have hA' : ⟪T x,Geometry.tensorCoordinates (A x)⟫_ℝ = D x := by
      unfold T D
      rw [tensor_inner_eq_trace _ _ hAx.2.1,trace_covD_stress hAx]
    rw [map_add,map_smul,map_smul,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      complement,map_sub,inner_sub_left]
    rw [show ⟪Geometry.tensorCoordinates (proj x),T x⟫_ℝ=divS Y x from
      (real_inner_comm _ _).trans hProj,
      show ⟪Geometry.tensorCoordinates (A x),T x⟫_ℝ=D x from
        (real_inner_comm _ _).trans hA']
    ring
  have hIso := isotropic_round_stress hn
  have hHc : Continuous (fun x => Geometry.tensorCoordinates (hessS f.val x)) :=
    (tensorCoordinatesCLM n).continuous.comp (contDiff_covD (contDiff_gradS hf)).continuous
  have hI : Integrable (fun x => ⟪Geometry.tensorCoordinates (hessS f.val x),T x⟫_ℝ) μ :=
    hIso.integrable (hHc.inner hT)
  have hII : Integrable (fun x => lapS f.val x*divS Y x) μ :=
    hIso.integrable ((Geometry.contDiff_lapS hf).continuous.mul (contDiff_divS hY).continuous)
  have hIII : Integrable (fun x => s*lapS f.val x*D x) μ :=
    (hIso.integrable ((Geometry.contDiff_lapS hf).continuous.mul hD)).const_mul s |>.congr
      (Eventually.of_forall fun _ => by simp only [Pi.mul_apply,mul_assoc])
  have hIJ : Integrable (fun x => s*(⟪Geometry.tensorCoordinates (hessS f.val x),T x⟫_ℝ -
      lapS f.val x*divS Y x)) μ := (hI.sub hII).const_mul s
  change ⟪Z u,TL⟫_ℝ = -(s*⟪roundH2Gradient u,YL⟫_ℝ)-s*⟪roundH2D n u,DL⟫_ℝ
  rw [hZ,hG,hL,integral_congr_ae hZ',integral_add hIJ hIII,integral_const_mul,integral_sub hI hII]
  have hGeq : (∫ x,⟪roundH2Gradient u x,Y x⟫_ℝ ∂μ) = ∫ x,⟪gradS f.val x,Y x⟫_ℝ ∂μ :=
    integral_congr_ae (hG'.mono fun _ hx => congrArg (fun v => ⟪v,Y _⟫_ℝ) hx)
  have hDeq : (∫ x,roundH2D n u x*D x ∂μ) = -(∫ x,lapS f.val x*D x ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact hD'.mono fun x hx => by
      change roundH2D n u x*D x = -(lapS f.val x*D x)
      rw [show roundH2D n u x= -lapS f.val x from hx,neg_mul]
  rw [hGeq,hDeq,show (∫ x,s*lapS f.val x*D x ∂μ) = s*∫ x,lapS f.val x*D x ∂μ from by
    simp_rw [mul_assoc]; rw [integral_const_mul]]
  change (∫ x,⟪Geometry.tensorCoordinates (hessS f.val x),T x⟫_ℝ ∂μ) +
    (∫ x,⟪gradS f.val x,Y x⟫_ℝ ∂μ) = ∫ x,lapS f.val x*divS Y x ∂μ at hBoch
  linear_combination s*hBoch

end YauGap.Endpoint
