module
public import Gap.Recovery.ActualPhaseP31HeatConvergence
public import Gap.Recovery.ActualPhaseP31TensorGreen

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem actual_gradient_square_tensor_memLp (hn : 0<n)
    (u : RoundDomain n) {B : ℝ} (hB : 0≤B)
    (hu : ∀ᵐ x ∂round n,|roundH2Value u x|≤B) :
    MemLp (fun x=>Geometry.tensorCoordinates ((innerSL ℝ (roundH2Gradient u x)).smulRight
      (roundH2Gradient u x))) 2 (round n) := by
  obtain ⟨f,g,hf,hg,hBounds,hULim,hVLim,hUPoint,hVPoint⟩ := bounded_round_heat_graph_joint_approximation hn u u hu hu
  obtain ⟨hd,hD⟩ := bounded_round_graph_gradient_L4 hn u hB f hf (fun j x hx=>(hBounds j x hx).1) hULim
  let J (v z : Amb n) := Geometry.tensorCoordinates ((innerSL ℝ v).smulRight z)
  have hJ : Continuous (Function.uncurry J) :=
    (continuous_jetRankOne.comp continuous_snd).clm_apply continuous_fst
  have hN (v z : Amb n) : ‖J v z‖≤(1:ℝ≥0)*‖v‖*‖z‖ := by
    have h := rank_one_hs_sq z v
    change ‖J v z‖^2=‖v‖^2*‖z‖^2 at h
    apply le_of_sq_le_sq _ (by positivity)
    simpa only [NNReal.coe_one,one_mul,mul_pow] using h.le
  exact MemLp.of_bilin J 1 hd hd hJ (ae_of_all _ fun x=>by exact_mod_cast hN _ _)

theorem actual_tensor_pair_square (T : End n) (v : Amb n) :
    ⟪Geometry.tensorCoordinates T,Geometry.tensorCoordinates ((innerSL ℝ v).smulRight v)⟫_ℝ=⟪T v,v⟫_ℝ := by
  let R := (innerSL ℝ v).smulRight v
  have hR (a b : Amb n) : ⟪R a,b⟫_ℝ=⟪a,R b⟫_ℝ := by
    change ⟪⟪v,a⟫_ℝ • v,b⟫_ℝ=⟪a,⟪v,b⟫_ℝ • v⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm a v,mul_comm]
  rw [tensor_inner_eq_trace _ _ hR]
  have he : R.comp T=((innerSL ℝ v).comp T).smulRight v := by
    ext1 z
    rfl
  rw [he]
  change LinearMap.trace ℝ (Amb n) (LinearMap.smulRight ((innerSL ℝ v).comp T).toLinearMap v)=_
  rw [LinearMap.trace_smulRight]
  exact real_inner_comm (T v) v

/-- Close the actual Green identity on the bounded weak graph through
strong Hilbert–Schmidt and current convergence. No smoothness of the
limiting tensor or pointwise derivative is required. -/
theorem actual_weak_tensor_green_limit (hn : 0<n)
    (u : RoundDomain n) {B : ℝ} (hB : 0≤B)
    (hu : ∀ᵐ x∂round n,|roundH2Value u x|≤B)
    {T : ℕ→Amb n→End n} {U : Amb n→End n} {D : Amb n→Amb n}
    (hT : ∀ j,IsRoundSymmetricTensor (T j))
    (hU : MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n))
    (hD : MemLp D 2 (round n))
    (hTL : Tendsto (fun j=>∫ x,‖Geometry.tensorCoordinates (T j x)-Geometry.tensorCoordinates (U x)‖^2∂round n) atTop (𝓝 0))
    (hDL : Tendsto (fun j=>∫ x,‖divTensor (T j) x-D x‖^2∂round n) atTop (𝓝 0)) :
    (∫ x,roundH2Value u x*⟪Geometry.tensorCoordinates (U x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
      -(∫ x,roundH2Value u x*⟪D x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫ x,⟪U x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n := by
  let F:=roundH2Value u
  let G:=roundH2Gradient u
  let H x:=Geometry.tensorCoordinates (roundH2Hess u x)
  let J x:=Geometry.tensorCoordinates ((innerSL ℝ (G x)).smulRight (G x))
  have hH := (Lp.memLp (roundHessCoordinateLp n u)).ae_eq (roundHessCoordinateLp_ae u)
  have hFH : MemLp (fun x=>F x • H x) 2 (round n) :=
    memLp_round_bdd_smul (Lp.aestronglyMeasurable F) hH hu
  have hFG : MemLp (fun x=>F x • G x) 2 (round n) :=
    memLp_round_bdd_smul (Lp.aestronglyMeasurable F) (Lp.memLp G) hu
  have hJ : MemLp J 2 (round n) := actual_gradient_square_tensor_memLp hn u hB hu
  have hT₂ j : MemLp (fun x=>Geometry.tensorCoordinates (T j x)) 2 (round n) :=
    memLp_roundSupport (round_support n) ((tensorCoordinatesCLM n).continuous.comp (hT j).smooth.continuous)
  have hD₂ j : MemLp (divTensor (T j)) 2 (round n) :=
    memLp_roundSupport (round_support n) (contDiff_divTensor (hT j).smooth).continuous
  have hL := actual_round_inner_tendsto_left hT₂ hU hFH hTL
  have hR := actual_round_inner_tendsto_left hD₂ hD hFG hDL
  have hQ := actual_round_inner_tendsto_left hT₂ hU hJ hTL
  have hEach (j : ℕ) :
      (∫ x,⟪Geometry.tensorCoordinates (T j x),F x • H x⟫_ℝ∂round n)=
        -(∫ x,⟪divTensor (T j) x,F x • G x⟫_ℝ∂round n)-
        ∫ x,⟪Geometry.tensorCoordinates (T j x),J x⟫_ℝ∂round n := by
    simpa only [real_inner_smul_right,J,actual_tensor_pair_square,F,H,G] using
      weak_round_hessian_tensor_multiplier_green hn u hB hu (hT j)
  have hEq := tendsto_nhds_unique hL ((hR.neg.sub hQ).congr fun j=>(hEach j).symm)
  simpa only [real_inner_smul_right,J,actual_tensor_pair_square,F,H,G] using hEq

end YauGap.Recovery
