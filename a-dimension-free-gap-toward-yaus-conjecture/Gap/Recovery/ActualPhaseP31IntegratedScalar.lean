module
public import Gap.Recovery.ActualPhaseP31PrimitiveLate
public import Gap.Recovery.ActualPhaseP31TransportBorel
public import Gap.Endpoint.MarkerIntegral

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

theorem P31_round_primitive_eq_integrateHeat (pair:SmoothPair ρ A)
    (w : Amb n→ℝ) {l:ℝ}(hl:0<l)(x:Amb n):
    Endpoint.roundHeatPrimitive n l (ρ*w) x=Transport.integrateHeat l (weighted ρ) w x:=by
  unfold Endpoint.roundHeatPrimitive Transport.integrateHeat
  rw [intervalIntegral.integral_of_le hl.le,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [heatApply,ite_eq_right hv.1.ne',weighted_integral_eq_mul pair]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by simp only [Pi.mul_apply,smul_eq_mul];ring

set_option maxHeartbeats 2200000 in
theorem actual_P31_common_graph_scalar_ae (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(W:ActualP31CommonJet B f){t h:ℝ}(ht:t∈Ioc 0 T)(hh:0<h):
    roundH2Value (actualP31CommonGraph W h t)=ᵐ[round n]
      fun x=>s⁻¹ * Transport.integrateHeat (h*t) (weighted ρ) (W.val t) x:=by
  rw [actualP31CommonGraph_at W hh ht]
  let g:=ρ*W.val t
  have hG:MemLp g 2 (round n):=actualP31CommonSourceLp W t ht
  have hP:0<p.upper:=by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hB:∀ᵐx∂round n,|g x|≤2*p.upper:=by
    filter_upwards [round_support n] with x hx
    unfold g
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (pair.2.2.2 x hx).1.le,abs_of_nonneg (W.bounded t x).1]
    exact (mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hP.le).trans_eq (mul_comm _ _)
  let z:=closedRecoveryPrimitive hn (mul_nonneg hh.le ht.1.le) hG
  have he:roundH2Value z=ᵐ[round n] Endpoint.roundHeatPrimitive n (h*t) g:=by
    change roundH2Value (roundPrimitiveGraphMap hn (mul_nonneg hh.le ht.1.le) (hG.toLp g))=ᵐ[round n] _
    rw [(roundPrimitiveGraphMap_spec hn (mul_nonneg hh.le ht.1.le) (hG.toLp g)).1]
    exact round_primitive_bounded_rep hn (mul_nonneg hh.le ht.1.le) (by positivity) hG hB
  change roundH2Value (s⁻¹ • z)=ᵐ[round n] _
  rw [map_smul]
  filter_upwards [he,Lp.coeFn_smul s⁻¹ (roundH2Value z)] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx,P31_round_primitive_eq_integrateHeat pair (W.val t) (mul_pos hh ht.1)]

set_option maxHeartbeats 3000000 in
theorem actual_P31_integrated_graph_value (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(hF:∀x,|f x|≤1)(W:ActualP31CommonJet B f){h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):
    roundH2Value (∫t,actualP31CommonGraph W h t∂logTime T)=ᵐ[round n]
      fun x=>s⁻¹*commonScalarHeatPrimitive n (weighted ρ) W.val h T x :=by
  obtain ⟨a,ha,hCut⟩:=actual_P31_common_late_cutoff B
  let ν:=(logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let G:=actualP31CommonGraph W h
  have hG:Integrable G (logTime T):=actual_P31_common_graph_log_integrable B W hh hT
  have hZero(t:ℝ)(ht:t∈Ioc 0 T)(hta:t≤a):G t=0:=by
    have hG':actualP31CommonChargeLp W t=0:=by
      apply Lp.ext
      filter_upwards [round_support n,(actualP31CommonCharge_memLp W t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with x hx he hz
      change actualP31CommonChargeLp W t x=actualP31CommonCharge W t x at he
      rw [he,hz,actualP31CommonCharge,ite_eq_left ht,(W.support t ht x (hCut t ht hta x hx)).1,mul_zero]
      rfl
    simp [G,actualP31CommonGraph,hG']
  have hEq:(∫t,G t∂logTime T)=∫t,G t∂ν:=by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases hc:t∈Ioi a
    · rw [indicator_of_mem hc]
    · rw [indicator_of_notMem hc,hZero t ht (le_of_not_gt hc)]
  rw [hEq,←roundH2Value.integral_comp_comm hG.integrableOn]
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨V,hV,hVe⟩:=moving_before_transport_borel (τ:=τ) W.measurable_val (a:=fun _=>0)
    (l:=fun t=>h*t) measurable_const (measurable_const.mul measurable_id)
  let M:=massConstant C*h^gainExponent
  have hM:0≤M:=by unfold M massConstant;have hC:=B.hc.trans_le B.hcc;have hh₀:=hh.1.le;positivity
  let g(z:ℝ×Amb n):=min M (max 0 (s⁻¹*V z))
  have hg:Measurable g:=measurable_const.min (measurable_const.max (hV.const_mul s⁻¹))
  have hgB:∀z,‖g z‖≤M:=fun z=>by
    rw [Real.norm_of_nonneg (le_min hM (le_max_left _ _))]
    exact min_le_left _ _
  have hVg(t:ℝ)(ht:t∈Ioc 0 T)(x:Amb n):V (t,x)=Transport.integrateHeat (h*t) τ (W.val t) x:=by
    rw [hVe t (mul_nonneg hh.1.le ht.1.le) x,intervalIntegral.integral_of_le (mul_nonneg hh.1.le ht.1.le),integral_Ioc_eq_integral_Ioo]
    rfl
  have hRep:∀ᵐt∂ν,roundH2Value (G t)=ᵐ[round n] fun x=>g (t,x):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    have hS:=actual_P31_common_primitive_before B hF W ht hh
    have hA:=actual_P31_common_graph_scalar_ae B W ht hh.1
    have hGraph:∀ᵐx∂round n,roundH2Value (G t) x∈Icc 0 M:=by
      unfold G
      rw [actualP31CommonGraph_at W hh.1 ht]
      exact hS.1
    filter_upwards [hA,hGraph] with x hx hb
    change roundH2Value (actualP31CommonGraph W h t) x=g (t,x)
    unfold g
    rw [hVg t ht x,←hx]
    rw [max_eq_right hb.1,min_eq_right hb.2]
  have hInt:Integrable (fun t=>roundH2Value (G t)) ν:=roundH2Value.integrable_comp hG.integrableOn
  have hp:=finite_time_L2_integral_ae (round n) ν g hg hgB _ hInt hRep
  refine hp.trans ?_
  have hA:∀ᵐt∂ν,∀ᵐx∂round n,g (t,x)=s⁻¹*V (t,x):=by
    filter_upwards [hRep,ae_restrict_of_ae (Comparison.ae_time T)] with t hR ht
    filter_upwards [hR,actual_P31_common_graph_scalar_ae B W ht hh.1] with x hx hy
    rw [hVg t ht x,←hy]
    exact hx.symm
  have hAA:∀ᵐz∂ν.prod (round n),g z=s⁻¹*V z:=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hg (hV.const_mul s⁻¹))).mpr hA
  have hP:∀ᵐx∂round n,∀ᵐt∂ν,g (t,x)=s⁻¹*V (t,x):=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAA)
  filter_upwards [hP] with x hx
  rw [integral_congr_ae hx,integral_const_mul]
  unfold commonScalarHeatPrimitive
  rw [←integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [Comparison.ae_time T] with t ht
  by_cases hlt:t∈Ioi a
  · simp only [indicator_of_mem hlt,hVg t ht x,τ]
  · rw [indicator_of_notMem hlt]
    unfold Transport.integrateHeat
    have hz:∀ v,(∫y,kernel n v x y * W.val t y∂weighted ρ)=0:=by
      intro v
      apply integral_eq_zero_of_ae
      filter_upwards [pair.2.2.1.2.1] with y hy
      rw [(W.support t ht y (hCut t ht (le_of_not_gt hlt) y hy)).1,mul_zero]
      rfl
    simp [hz]

end YauGap.Recovery
