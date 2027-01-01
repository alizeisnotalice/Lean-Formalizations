module
public import Gap.Recovery.ActualPhaseP31AccumulatedFields
public import Gap.Recovery.ActualPhaseP31AccumulatedCurrent

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ν:Measure ℝ}[IsFiniteMeasure ν]

theorem P31_integral_inner_left {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][CompleteSpace V]
    {f:ℝ→V}(hf:Integrable f ν)(v:V):
    ⟪∫t,f t∂ν,v⟫_ℝ=∫t,⟪f t,v⟫_ℝ∂ν:=by
  rw [real_inner_comm]
  change (innerSL ℝ v) (∫t,f t∂ν)=_
  rw [←(innerSL ℝ v).integral_comp_comm hf]
  apply integral_congr_ae
  exact ae_of_all _ fun t=>by
    change ⟪v,f t⟫_ℝ=⟪f t,v⟫_ℝ
    exact real_inner_comm _ _

set_option maxHeartbeats 2600000 in
theorem P31_integrated_green_general
    (u:RoundDomain n){M:ℝ}(hM:0≤M)(hu:∀ᵐx∂round n,|roundH2Value u x|≤M)
    {P:ℝ→Amb n→End n}{D:ℝ→Amb n→Amb n}
    (hPm:Measurable (Function.uncurry P))
    (hDm:MemLp (fun z:Amb n×ℝ=>D z.2 z.1) 2 ((round n).prod ν))
    {B:ℝ}(hB:0≤B)(hP:∀ᵐz∂(round n).prod ν,‖P z.2 z.1‖≤B)
    (hGreen:∀ᵐt∂ν,
      (∫x,roundH2Value u x*⟪Geometry.tensorCoordinates (P t x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫x,roundH2Value u x*⟪D t x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫x,⟪P t x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n):
    let T x:=∫t,P t x∂ν
    let R x:=∫t,D t x∂ν
    (∫x,roundH2Value u x*⟪Geometry.tensorCoordinates (T x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫x,roundH2Value u x*⟪R x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫x,⟪T x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n :=by
  intro T R
  let μ:=round n
  let F:=roundH2Value u
  let G:=roundH2Gradient u
  let H x:=Geometry.tensorCoordinates (roundH2Hess u x)
  let J:=tensorCoordinatesCLM n
  let p(z:Amb n×ℝ):=P z.2 z.1
  let d(z:Amb n×ℝ):=D z.2 z.1
  have hp:Measurable p:=hPm.comp measurable_swap
  have hpL:MemLp p 2 (μ.prod ν):=MemLp.of_bound hp.aestronglyMeasurable B hP
  have hpCoord:MemLp (fun z:Amb n×ℝ=>J (p z)) 2 (μ.prod ν):=J.comp_memLp' hpL
  have hH:MemLp H 2 μ:=(Lp.memLp (roundHessCoordinateLp n u)).ae_eq (roundHessCoordinateLp_ae u)
  have hFH:MemLp (fun x=>F x • H x) 2 μ:=memLp_round_bdd_smul (Lp.aestronglyMeasurable _) hH hu
  have hFG:MemLp (fun x=>F x • G x) 2 μ:=memLp_round_bdd_smul (Lp.aestronglyMeasurable _) (Lp.memLp G) hu
  let E₁(z:Amb n×ℝ):=F z.1*⟪J (p z),H z.1⟫_ℝ
  let E₂(z:Amb n×ℝ):=F z.1*⟪d z,G z.1⟫_ℝ
  let E₃(z:Amb n×ℝ):=⟪p z (G z.1),G z.1⟫_ℝ
  have hE₁:Integrable E₁ (μ.prod ν):=by
    refine (P31_finite_integrable_inner_pair hpCoord hFH).congr ?_
    exact ae_of_all _ fun z=>by
      change ⟪F z.1 • H z.1,J (p z)⟫_ℝ=F z.1*⟪J (p z),H z.1⟫_ℝ
      rw [real_inner_smul_left,real_inner_comm (H z.1)]
  have hE₂:Integrable E₂ (μ.prod ν):=by
    refine (P31_finite_integrable_inner_pair hDm hFG).congr ?_
    exact ae_of_all _ fun z=>by
      change ⟪F z.1 • G z.1,d z⟫_ℝ=F z.1*⟪d z,G z.1⟫_ℝ
      rw [real_inner_smul_left,real_inner_comm (G z.1)]
  have hG:MemLp (fun z:Amb n×ℝ=>G z.1) 2 (μ.prod ν):=(Lp.memLp G).comp_fst ν
  have hE₃m:AEStronglyMeasurable E₃ (μ.prod ν):=
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hp.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)).inner hG.aestronglyMeasurable
  have hE₃:Integrable E₃ (μ.prod ν):=by
    refine ((hG.integrable_norm_pow (p:=2) (by norm_num)).const_mul B).mono' hE₃m ?_
    filter_upwards [hP] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_right
      (((p z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (norm_nonneg _))).trans_eq (by ring))
  have hpI:∀ᵐx∂μ,Integrable (fun t=>p (x,t)) ν:=(hpL.integrable (by norm_num)).prod_right_ae
  have hdI:∀ᵐx∂μ,Integrable (fun t=>d (x,t)) ν:=(hDm.integrable (by norm_num)).prod_right_ae
  have e₁:(∫x,F x*⟪J (T x),H x⟫_ℝ∂μ)=∫t,∫x,E₁ (x,t)∂μ∂ν:=by
    rw [←integral_prod_symm E₁ hE₁,integral_prod E₁ hE₁]
    apply integral_congr_ae
    filter_upwards [hpI] with x hx
    change F x*⟪J (∫t,p (x,t)∂ν),H x⟫_ℝ=∫t,F x*⟪J (p (x,t)),H x⟫_ℝ∂ν
    rw [←J.integral_comp_comm hx,integral_const_mul,P31_integral_inner_left (J.integrable_comp hx)]
  have e₂:(∫x,F x*⟪R x,G x⟫_ℝ∂μ)=∫t,∫x,E₂ (x,t)∂μ∂ν:=by
    rw [←integral_prod_symm E₂ hE₂,integral_prod E₂ hE₂]
    apply integral_congr_ae
    filter_upwards [hdI] with x hx
    change F x*⟪∫t,d (x,t)∂ν,G x⟫_ℝ=∫t,F x*⟪d (x,t),G x⟫_ℝ∂ν
    rw [integral_const_mul,P31_integral_inner_left hx]
  have e₃:(∫x,⟪T x (G x),G x⟫_ℝ∂μ)=∫t,∫x,E₃ (x,t)∂μ∂ν:=by
    rw [←integral_prod_symm E₃ hE₃,integral_prod E₃ hE₃]
    apply integral_congr_ae
    filter_upwards [hpI] with x hx
    let C:End n→L[ℝ]ℝ:=(innerSL ℝ (G x)).comp (ContinuousLinearMap.apply ℝ (Amb n) (G x))
    rw [real_inner_comm]
    change C (∫t,p (x,t)∂ν)=_
    rw [←C.integral_comp_comm hx]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by
      change ⟪G x,p (x,t) (G x)⟫_ℝ=⟪p (x,t) (G x),G x⟫_ℝ
      exact real_inner_comm _ _
  change (∫x,F x*⟪J (T x),H x⟫_ℝ∂μ)=-(∫x,F x*⟪R x,G x⟫_ℝ∂μ)-(∫x,⟪T x (G x),G x⟫_ℝ∂μ)
  have hNeg:Integrable (fun t=> -(∫x,E₂ (x,t)∂μ)) ν:=hE₂.integral_prod_right.neg
  rw [e₁,e₂,e₃,←integral_neg,←integral_sub hNeg hE₃.integral_prod_right]
  apply integral_congr_ae
  exact hGreen
end YauGap.Recovery
