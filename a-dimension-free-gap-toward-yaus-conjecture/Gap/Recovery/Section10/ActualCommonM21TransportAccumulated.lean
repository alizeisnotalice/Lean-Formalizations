module
public import Gap.Recovery.ActualPhaseP31AnnulusTraceTime
public import Gap.Recovery.Section10.ActualCommonM21TransportUnscaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
set_option maxHeartbeats 3000000 in
theorem actual_M20_accumulated_annulus_trace (B:Transport.Range Q c C T)
    {r:ℝ}(hr:r∈Ioc 0 1){Y:ℝ→Amb n→E}
    (hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb:centralSource Q c C T Y)(hi:sourceCost Q T Y≠⊤)
    (a:ℝ→ℝ)(ham:Measurable a)(ha:∀t∈Ioc 0 T,0<a t∧a t≤r*t):
    (∀ᵐx∂Q.law,Integrable (fun t=>∫z in a t..r*t,∫y,kernel n z x y•Y t y∂weighted ρ) (logTime T))∧
    (∫⁻x,‖s⁻¹ • (∫t,(∫z in a t..r*t,∫y,kernel n z x y•Y t y∂weighted ρ)∂logTime T)‖ₑ^2∂Q.law)≤
      ENNReal.ofReal (transportConstant C*residence c C*r^(2*Comparison.gainExponent))*sourceCost Q T Y:=by
  classical
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  let τ:=weighted ρ
  let μ:=logTime T
  obtain ⟨v,hv,hRep,hvCost⟩:=ratio_exists Q B.hs hY hb hi
  let L(x:Amb n)(q:ℝ×Amb n):ℝ≥0∞:=if q.1∈Ioc 0 T then
    (centralBand c C s Q.scale q.1).indicator (actualP31AnnulusKernel (a q.1) (r*q.1) x) q.2 else 0
  have hLm:Measurable (Function.uncurry L):=by
    let U:((Amb n×(ℝ×Amb n))×ℝ)→ℝ≥0∞:=fun q=>if q.2∈Ioc (a q.1.2.1) (r*q.1.2.1) then ENNReal.ofReal (kernel n q.2 q.1.1 q.1.2.2) else 0
    have hU:Measurable U:=by
      apply Measurable.ite _ ((Transfer.kernel_measurable measurable_snd measurable_fst.fst measurable_fst.snd.snd).ennreal_ofReal) measurable_const
      exact (measurableSet_lt (ham.comp measurable_fst.snd.fst) measurable_snd).inter (measurableSet_le measurable_snd (measurable_const.mul measurable_fst.snd.fst))
    have hI(x:Amb n×(ℝ×Amb n)):(∫⁻ z,U (x,z))=actualP31AnnulusKernel (a x.2.1) (r*x.2.1) x.1 x.2.2:=by
      unfold actualP31AnnulusKernel
      rw [←lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      unfold U
      by_cases hz:z∈Ioc (a x.2.1) (r*x.2.1)
      · rw [if_pos hz,indicator_of_mem hz]
      · rw [if_neg hz,indicator_of_notMem hz]
    have hm:Measurable (fun q:Amb n×(ℝ×Amb n)=>actualP31AnnulusKernel (a q.2.1) (r*q.2.1) q.1 q.2.2):=by
      simp_rw [←hI]
      exact hU.lintegral_prod_right'
    have hBand:MeasurableSet {q:Amb n×(ℝ×Amb n)|q.2.2∈centralBand c C s Q.scale q.2.1}:=by
      have hF:Measurable (fun q:Amb n×(ℝ×Amb n)=>Q.scale q.2.1 q.2.2):=(Q.scale_joint_measurable B.hs.le).comp measurable_snd
      exact hF measurableSet_Icc
    have hM:Measurable (fun q:Amb n×(ℝ×Amb n)=>(centralBand c C s Q.scale q.2.1).indicator (actualP31AnnulusKernel (a q.2.1) (r*q.2.1) q.1) q.2.2):=by
      change Measurable (fun q:Amb n×(ℝ×Amb n)=>if q∈{q:Amb n×(ℝ×Amb n)|q.2.2∈centralBand c C s Q.scale q.2.1} then _ else 0)
      exact hm.ite hBand measurable_const
    exact hM.ite (measurable_fst.comp measurable_snd measurableSet_Ioc) measurable_const
  have hDom(x:Amb n)(q:ℝ×Amb n):L x q≤summedKernel s c C r Q.scale x q:=by
    by_cases ht:q.1∈Ioc 0 T
    · by_cases hy:q.2∈centralBand c C s Q.scale q.1
      · simp only [L,if_pos ht,summedKernel,localKernel,indicator_of_mem hy]
        exact actualP31AnnulusKernel_le (ha q.1 ht).1 x q.2
      · simp [L,ht,summedKernel,localKernel,hy]
    · have he:L x q=0:=by unfold L;rw [if_neg ht]
      rw [he];exact zero_le
  have hSchur:=summed_schur B hr
  have hL:=hSchur.mono hLm (ae_of_all _ fun x=>ae_of_all _ (hDom x)) (ae_of_all _ fun q=>ae_of_all _ fun x=>hDom x q)
  have hvFin: (∫⁻q,‖v q‖ₑ^2∂μ.prod Q.law)≠⊤:=hvCost.trans_ne hi
  have he:∀ᵐ x∂Q.law,∀ᵐt∂μ,
      (∫z in a t..r*t,∫y,kernel n z x y•Y t y∂τ)=Schur.transform Q.law (fun x y=>L x (t,y)) (fun y=>v (t,y)) x:=by
    filter_upwards [law_support Q,hSchur.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hvFin] with x hx hf
    have hm:Measurable (fun q=>summedKernel s c C r Q.scale x q*‖v q‖ₑ):=(measurable_at hSchur.meas x).mul hv.eNorm
    unfold Schur.action at hf
    rw [lintegral_prod _ hm.aemeasurable] at hf
    filter_upwards [Comparison.ae_time T,hRep,ae_lt_top hm.lintegral_prod_right' hf.ne] with t ht hRep hFin
    let I:=centralBand c C s Q.scale t
    have hI:MeasurableSet I:=band_measurable Q B.hs.le _ _ _
    have hfin:(∫⁻y in I,primitiveKernel (r*t) x y*‖v (t,y)‖ₑ∂Q.law)<⊤:=by
      rw [←lintegral_indicator hI]
      refine lt_of_le_of_lt ?_ hFin
      apply lintegral_mono
      intro y
      by_cases hy:y∈I <;> simp [summedKernel,localKernel,show centralBand c C s Q.scale t=I from rfl,hy]
    have hEq:(∫z in a t..r*t,∫y,kernel n z x y•Y t y∂τ)=
        (∫z in a t..r*t,∫y,kernel n z x y•v (t,y)∂Q.law.restrict I):=by
      rw [intervalIntegral.integral_of_le (ha t ht).2,intervalIntegral.integral_of_le (ha t ht).2]
      apply integral_congr_ae
      apply ae_of_all
      intro l
      change (∫y,kernel n l x y•Y t y∂τ)=∫y,kernel n l x y•v (t,y)∂Q.law.restrict I
      rw [←integral_indicator hI,law_integral Q B.hs]
      apply integral_congr_ae
      filter_upwards [hRep] with y hy
      rw [hy]
      by_cases hy:y∈I
      · simp only [supportedSource,show centralBand c C s Q.scale t=I from rfl,indicator_of_mem hy]
        exact smul_comm _ _ _
      · simp [supportedSource,show centralBand c C s Q.scale t=I from rfl,hy]
    have hvSlice:StronglyMeasurable (fun y=>v (t,y)):=hv.comp_measurable (measurable_const.prodMk measurable_id)
    rw [hEq,actual_P31_annular_heat_eq hn (ae_restrict_of_ae (law_support Q)) (ha t ht).1 (ha t ht).2 hx hvSlice hfin,←integral_indicator hI]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change I.indicator (fun y=>(actualP31AnnulusKernel (a t) (r*t) x y).toReal•v (t,y)) y=(L x (t,y)).toReal•v (t,y)
    unfold L
    rw [if_pos ht]
    by_cases hy:y∈I <;> simp [show centralBand c C s Q.scale t=I from rfl,hy]
  have hRepr:∀ᵐx∂Q.law,Integrable (fun t=>∫z in a t..r*t,∫y,kernel n z x y•Y t y∂τ) μ∧
    (∫t,(∫z in a t..r*t,∫y,kernel n z x y•Y t y∂τ)∂μ)=Schur.transform (μ.prod Q.law) L v x:=by
    filter_upwards [he,hL.product_integral ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hvFin] with x hx hi'
    have hx': (fun t=>∫z in a t..r*t,∫y,kernel n z x y•Y t y∂τ)=ᵐ[μ] (fun t=>∫y,(L x (t,y)).toReal•v (t,y)∂Q.law):=hx
    exact ⟨hi'.1.congr hx'.symm,(integral_congr_ae hx').trans hi'.2.symm⟩
  refine ⟨hRepr.mono fun _ hx=>hx.1,?_⟩
  rw [←hvCost]
  refine le_trans ?_ (normalize_bound (B.hc.trans_le B.hcc) B.hs hr.1 (residence_nonneg B.hc B.hcc) (hL.square hv))
  apply lintegral_mono_ae
  filter_upwards [hRepr] with x hx
  rw [hx.2]
end YauGap.Recovery
