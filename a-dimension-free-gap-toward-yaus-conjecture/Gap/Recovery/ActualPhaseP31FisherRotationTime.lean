module
public import Gap.Recovery.ActualPhaseP31AccumulatedFields
public import Gap.Recovery.ActualPhaseP31RealCostReadout
public import Gap.Recovery.ActualPhaseP31FisherTime
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f)

set_option maxHeartbeats 2000000 in
theorem actual_P31_rotated_fisher_at
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){t h:ℝ}(ht:t∈Ioc 0 T)(hh:0<h):
    ActualWeakFisher (P31rotatedStress W h t) (P31rotatedCurrent W h t) (P31rotatedFisher W h t)∧
    Integrable (P31rotatedFisher W h t) (round n)∧
    (∫x,P31rotatedFisher W h t x∂round n)=∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ:=by
  let w:=W.val t
  let dw:=W.grad t
  let S:=stressSource ρ A w
  let C x:=ρ x • A x
  let D x:=C x (dw x)
  let J x:=ρ x*(⟪A x (dw x),dw x⟫_ℝ/w x)
  have hwm:Measurable w:=Measurable.of_uncurry_left W.measurable_val
  have hdm:Measurable dw:=Measurable.of_uncurry_left W.measurable_grad
  have hSm:Measurable S:=(pair.1.continuous.measurable.mul hwm).smul pair.2.1.continuous.measurable
  have hC:Continuous C:=pair.1.continuous.smul pair.2.1.continuous
  have hDm:Measurable D:=(continuous_fst.clm_apply continuous_snd).measurable.comp (hC.measurable.prodMk hdm)
  have hJm:Measurable J:=pair.1.continuous.measurable.mul
    ((((continuous_fst.clm_apply continuous_snd).measurable.comp (pair.2.1.continuous.measurable.prodMk hdm)).inner hdm).div hwm)
  have hI:= (actual_P31_common_jet_fisher B hf hfC hF hSupp W ht).2.1
  have hS:=actual_projected_source_coordinate_memLp pair (W.weak t ht).1
  have hD:=phase_memLp_fiber (W.weak t ht).2.1 hC
  have hfis:ActualWeakFisher S D J:=actual_weak_source_fisher pair (ae_of_all _ fun x=>(W.bounded t x).1) (W.zero t ht)
  have hR:=hfis.rotate hn (mul_pos hh ht.1) hSm hDm hJm (hS.integrable (by norm_num)) (hD.integrable (by norm_num)) hI
  have hJi:=((rotation_marginal hn (h*t).toNNReal).integrable_comp_of_integrable hI).integral_prod_left
  refine ⟨hR,hJi,?_⟩
  change (∫x,scalarRotationHeat hn (h*t).toNNReal J x∂round n)=_
  rw [P31_scalar_rotation_integral (h*t).toNNReal hI,weighted_integral_eq_mul pair]

set_option maxHeartbeats 2300000 in
theorem actual_P31_rotated_fisher_prod_integrable
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0){h:ℝ}(hh:0<h)
    (hFin:(∫⁻t,∫⁻x,ENNReal.ofReal (⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x)∂weighted ρ∂logTime T)≠⊤):
    Integrable (fun z:Amb n×ℝ=>P31rotatedFisher W h z.2 z.1) ((round n).prod (logTime T)) :=by
  let μ:=round n
  let ν:=logTime T
  let F(z:Amb n×ℝ):=P31rotatedFisher W h z.2 z.1
  have hFm:Measurable F:=(actual_P31_rotated_fields_measurable W h).2.2.2.2.comp measurable_swap
  refine (integrable_prod_iff' hFm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_time T] with t ht
    exact (actual_P31_rotated_fisher_at W hf hfC hF hSupp ht hh).2.1
  · let G t:=∫x,‖F (x,t)‖∂μ
    have hGm:Measurable G:=hFm.norm.stronglyMeasurable.integral_prod_left'.measurable
    have hG:∀ᵐt∂ν,0≤G t:=ae_of_all _ fun _=>integral_nonneg fun _=>norm_nonneg _
    refine ⟨hGm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hG).mpr ?_⟩
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hFin)
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    have hJ:=actual_P31_rotated_fisher_at W hf hfC hF hSupp ht hh
    have he:G t=∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ:=by
      unfold G
      rw [integral_congr_ae (hJ.1.nonneg.mono fun x hx=>Real.norm_of_nonneg hx)]
      exact hJ.2.2
    rw [he,actual_P31_fisher_ofReal W hf hfC hF hSupp ht]
end YauGap.Recovery
