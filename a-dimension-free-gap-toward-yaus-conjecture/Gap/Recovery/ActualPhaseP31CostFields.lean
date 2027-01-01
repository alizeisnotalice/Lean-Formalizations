module
public import Gap.Recovery.ActualPhaseP31CommonBorelJets
public import Gap.Recovery.ActualPhaseP31M22BudgetRow
public import Gap.Core.Transfer.Measurable
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
variable {B:Transport.Range X c C T}{f:ℝ→ℝ}

theorem actual_P31_common_cost_measurable (W:ActualP31CommonJet B f) :
    Measurable (fun t=>∫x,chargeDefectDensity ρ (W.val t) A x∂round n) ∧
    Measurable (fun t=>∫x,W.val t x∂weighted ρ) ∧
    Measurable (fun t=>∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ) :=by
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  have hρ:Measurable (fun z:ℝ×Amb n=>ρ z.2):=pair.1.continuous.measurable.comp measurable_snd
  have hA:Measurable (fun z:ℝ×Amb n=>A z.2):=pair.2.1.continuous.measurable.comp measurable_snd
  have hm:Measurable (fun z:ℝ×Amb n=>hsSq (complement A z.2)):=
    ((continuous_hsSq (n:=n)).comp (continuous_complement pair.2.1.continuous)).measurable.comp measurable_snd
  refine ⟨?_,W.measurable_val.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  · exact (((hρ.pow_const 2).mul (W.measurable_val.pow_const 2)).mul (measurable_const.sub hm)).stronglyMeasurable.integral_prod_right'.measurable
  · exact ((((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk W.measurable_grad)).inner
       W.measurable_grad).div W.measurable_val).stronglyMeasurable.integral_prod_right'.measurable

theorem actual_P31_input_cost_measurable (pair:SmoothPair ρ A) {dG:ℝ→Amb n→Amb n} (hdG:Measurable (Function.uncurry dG)) :
    Measurable (fun t=>(∫x,s*‖dG t x‖^2∂round n)+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ)):=by
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  have hA:Measurable (fun z:ℝ×Amb n=>A z.2):=pair.2.1.continuous.measurable.comp measurable_snd
  exact ((hdG.norm.pow_const 2).const_mul s).stronglyMeasurable.integral_prod_right'.measurable.add
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hdG)).inner hdG).stronglyMeasurable.integral_prod_right'.measurable

theorem actual_P31_common_angle_measurable (W:ActualP31CommonJet B f)
    (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hf:ContDiff ℝ ∞ f)(hF:∀x,|f x|≤1){h:ℝ}(hh:0<h):
    AEMeasurable (fun t=>RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n)
      ((W₀*commonScaleFactor X (f^2) t)∘radial n)) (logTime T):=by
  let U(t:ℝ)(x:Amb n):=tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t)) x
  let q(t:ℝ)(x:Amb n):=scalarRotationHeat hn (h*t).toNNReal (ρ*(W.val t)) x
  have hρ:Measurable (fun z:ℝ×Amb n=>ρ z.2):=pair.1.continuous.measurable.comp measurable_snd
  have hA:Measurable (fun z:ℝ×Amb n=>complement A z.2):=(continuous_complement pair.2.1.continuous).measurable.comp measurable_snd
  have hU:Measurable (Function.uncurry U):=moving_tensor hn (measurable_const.mul measurable_fst)
    measurable_snd (((pair.1.continuous.measurable.comp measurable_snd).mul (W.measurable_val.comp (measurable_fst.fst.prodMk measurable_snd))).smul ((continuous_complement pair.2.1.continuous).measurable.comp measurable_snd))
  have hq:Measurable (Function.uncurry q):=moving_scalar hn (measurable_const.mul measurable_fst)
    measurable_snd ((pair.1.continuous.measurable.comp measurable_snd).mul (W.measurable_val.comp (measurable_fst.fst.prodMk measurable_snd)))
  let F(t:ℝ)(x:Amb n):=W₀ x*ρ x*angle A (U t) (q t) x
  have hFm:Measurable (Function.uncurry F):=
    ((hW₀.meas.comp measurable_snd).mul hρ).mul (hq.sub
      (((tensorCoordinatesCLM n).continuous.measurable.comp hA).inner ((tensorCoordinatesCLM n).continuous.measurable.comp hU)))
  refine ((hFm.stronglyMeasurable.integral_prod_right' (ν:=round n)).measurable.aemeasurable).congr ?_
  filter_upwards [ae_time T] with t ht
  rw [←actual_common_P31_angle_cost_at B hf.continuous.measurable hF W W₀ hW₀ hW ht hh]
  apply integral_congr_ae
  filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hW] with x hx
  change W₀ x*ρ x*angle A (U t) (q t) x=X.weight x*ρ x*angle A (U t) (q t) x
  rw [hx]

theorem actual_P31_common_trace_measurable (W:ActualP31CommonJet B f)
    (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    {h:ℝ}(hh:0<h):
    AEMeasurable (fun t=>if ht:t∈Ioc 0 T then
      ∫x,X.weight x*⟪A x (roundH2Gradient (actualP31CommonPrimitive W h t hh ht) x),
        roundH2Gradient (actualP31CommonPrimitive W h t hh ht) x⟫_ℝ∂weighted ρ else 0) (logTime T) :=by
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  obtain ⟨d,H,hd,hH,hde,hHe⟩:=actual_P31_common_graph_borel_jets W h
  have hA:Measurable (fun z:ℝ×Amb n=>A z.2):=pair.2.1.continuous.measurable.comp measurable_snd
  let F(t:ℝ)(x:Amb n):=W₀ x*⟪A x (d t x),d t x⟫_ℝ
  have hm:Measurable (Function.uncurry F):=(hW₀.meas.comp measurable_snd).mul
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hd)).inner hd)
  refine (hm.stronglyMeasurable.integral_prod_right' (ν:=weighted ρ)).measurable.aemeasurable.congr ?_
  filter_upwards [ae_time T] with t ht
  rw [dif_pos ht]
  apply integral_congr_ae
  filter_upwards [hW,(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (hde t)] with x hx hy
  rw [actualP31CommonGraph_at W hh ht] at hy
  change W₀ x*⟪A x (d t x),d t x⟫_ℝ=_
  rw [hx,hy]
end YauGap.Recovery
