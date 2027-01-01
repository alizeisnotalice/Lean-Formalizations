module
public import Gap.Recovery.Section8.ActualM20FarTrace
public import Gap.Recovery.ActualPhaseP31BeforeTransport
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1800000 in
theorem M20_before_far_row (B:Range S c C T){r L t:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)(ht:t∈Ioc 0 T){x:Amb n}(hx:‖x‖=Real.sqrt n):
    (∫⁻y,M20FarKernel S c C r L x (t,y)∂S.law)≤
      ENNReal.ofReal (spatialMass C s r*Real.exp (-(Comparison.rate*L^2))):=by
  have hC:=B.hc.trans_le B.hcc
  have hM:0≤spatialMass C s r:=by unfold spatialMass massConstant;have hs:=B.hs;have hr₀:=hr.1;positivity
  by_cases hFar:L<distBand c C s S.scale t x
  · simp only [M20FarKernel,if_pos hFar,summedKernel]
    rw [local_row B.hs S c C r t hx]
    refine (M20_single_upper_strong S B.hs B.hc B.hcc ht.1 (B.time ht).1 (B.time ht).2 hr hx).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    have hRate:0≤Comparison.rate:=by unfold Comparison.rate bandHeatExponent;positivity
    have hSq:L^2≤(distBand c C s S.scale t x)^2:=pow_le_pow_left₀ hL hFar.le 2
    nlinarith only [mul_le_mul_of_nonneg_left hSq hRate,mul_nonneg hRate (sq_nonneg (distBand c C s S.scale t x))]
  · simp only [M20FarKernel,if_neg hFar,lintegral_zero];exact zero_le
set_option maxHeartbeats 600000 in
theorem M20_before_far_measurable (B:Range S c C T)(r L t:ℝ):
    Measurable (Function.uncurry (fun x y=>M20FarKernel S c C r L x (t,y))) :=by
  let e:Amb n×Amb n→Amb n×(ℝ×Amb n):=fun q=>(q.1,t,q.2)
  have he:Measurable e:=measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  change Measurable ((Function.uncurry (M20FarKernel S c C r L)) ∘ e)
  exact (M20FarKernel_measurable B r L).comp he
set_option maxHeartbeats 600000 in
theorem M20_before_far_dom (r L t:ℝ)(x y:Amb n):
    M20FarKernel S c C r L x (t,y)≤localKernel s c C r S.scale t x y:=by
  unfold M20FarKernel
  by_cases hFar:L<distBand c C s S.scale t x
  · rw [if_pos hFar];exact le_rfl
  · rw [if_neg hFar];exact bot_le
set_option maxHeartbeats 600000 in
theorem M20_before_far_col (B:Range S c C T){r L t:ℝ}(hr:r∈Ioc 0 1)(ht:t∈Ioc 0 T){y:Amb n}(hy:‖y‖=Real.sqrt n):
  (∫⁻x,M20FarKernel S c C r L x (t,y)∂S.law)≤ENNReal.ofReal (columnMass C s r):=by
  refine le_trans (b:=∫⁻x,localKernel s c C r S.scale t x y∂S.law) ?_ (local_col B ht hr hy)
  exact lintegral_mono (fun x=>M20_before_far_dom (S:=S) (c:=c) (C:=C) r L t x y)
set_option maxHeartbeats 1000000 in
theorem actual_M20_before_far_schur (B:Range S c C T){r L t:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)(ht:t∈Ioc 0 T):
    Schur.Bounds S.law S.law (fun x y=>M20FarKernel S c C r L x (t,y))
      (ENNReal.ofReal (spatialMass C s r*Real.exp (-(Comparison.rate*L^2))))
      (ENNReal.ofReal (columnMass C s r)):=by
  refine ⟨M20_before_far_measurable B r L t,?_,?_⟩
  · exact (law_support S).mono (fun x hx=>M20_before_far_row B hr hL ht hx)
  · exact (law_support S).mono (fun y hy=>M20_before_far_col (L:=L) B hr ht hy)
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
set_option maxHeartbeats 2300000 in
theorem actual_M20_before_far_trace_at (B:Range S c C T){r L t:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)(ht:t∈Ioc 0 T)
    {Y v:Amb n→E}(hv:StronglyMeasurable v)(hi:(∫⁻y,‖v y‖ₑ^2∂S.law)≠⊤)(hy:Y=ᵐ[weighted ρ]supportedSource S c C t v):
    (∫⁻x,‖s⁻¹ • (if L<distBand c C s S.scale t x then integrateHeat (r*t) (weighted ρ) Y x else 0)‖ₑ^2∂S.law)≤
      ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*(∫⁻y,‖v y‖ₑ^2∂S.law):=by
  let _ : IsFiniteMeasure S.law:=law_finite S B.hs.le
  let F x y:=M20FarKernel S c C r L x (t,y)
  have hB:=actual_M20_before_far_schur B hr hL ht
  have hRaw:=local_schur B ht hr
  have hEq:∀ᵐx∂S.law,(if L<distBand c C s S.scale t x then integrateHeat (r*t) (weighted ρ) Y x else 0)=Schur.transform S.law F v x:=by
    filter_upwards [law_support S,hRaw.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hi] with x hx hf
    by_cases hFar:L<distBand c C s S.scale t x
    · rw [if_pos hFar,heat_congr hy]
      have h:=convert_at S B.hs c C r t hx hv hf
      simpa only [F,M20FarKernel,if_pos hFar,summedKernel,Schur.transform] using h
    · rw [if_neg hFar]
      simp [Schur.transform,F,M20FarKernel,if_neg hFar]
  have hNorm:=normalize_bound (v:=fun x=>Schur.transform S.law F v x) (B.hc.trans_le B.hcc) B.hs hr.1 (Real.exp_nonneg _) (hB.square hv)
  refine le_trans ?_ hNorm
  apply lintegral_mono_ae
  filter_upwards [hEq] with x hx
  rw [hx]
set_option maxHeartbeats 1900000 in
theorem actual_M20_before_far_trace (B:Range S c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    {Y:ℝ→Amb n→E}(hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hBand:centralSource S c C T Y)(hFin:sourceCost S T Y≠⊤):
    (∫⁻t,∫⁻x,‖s⁻¹ • (if L<distBand c C s S.scale t x then integrateHeat (r*t) (weighted ρ) (Y t) x else 0)‖ₑ^2∂S.law∂logTime T)≤
      ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*sourceCost S T Y:=by
  let _ : IsFiniteMeasure S.law:=law_finite S B.hs.le
  obtain ⟨v,hv,hRep,hvCost⟩:=ratio_exists S B.hs hY hBand hFin
  have hV:(∫⁻t,∫⁻y,‖v (t,y)‖ₑ^2∂S.law∂logTime T)=sourceCost S T Y:=by rw [←lintegral_prod _ (hv.eNorm.pow_const (2:ℕ)).aemeasurable,hvCost]
  have hF:∀ᵐt∂logTime T,(∫⁻y,‖v (t,y)‖ₑ^2∂S.law)≠⊤:=(ae_lt_top (hv.eNorm.pow_const (2:ℕ)).lintegral_prod_right' (hV.trans_ne hFin)).mono fun _ h=>h.ne
  rw [←hV,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [Comparison.ae_time T,hRep,hF] with t ht he hf
  exact actual_M20_before_far_trace_at B hr hL ht (hv.comp_measurable (measurable_const.prodMk measurable_id)) hf he
end YauGap.Transport
