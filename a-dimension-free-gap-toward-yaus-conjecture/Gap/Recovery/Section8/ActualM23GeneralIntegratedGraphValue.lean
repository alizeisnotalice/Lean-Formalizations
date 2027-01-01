module
public import Gap.Recovery.Section8.ActualM23GeneralGraph
public import Gap.Recovery.Section8.ActualM20ScalarHeatJoint
public import Gap.Recovery.ActualPhaseP31IntegratedScalar
public import Gap.Recovery.Section10.FiniteTimeVectorIntegral
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 2200000 in
theorem M23_general_graph_scalar_ae (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M){t h:ℝ}(ht:t∈Ioc 0 T)(hh:0<h):
    roundH2Value (J.graph B h t)=ᵐ[round n]fun x=>s⁻¹*integrateHeat (h*t) (weighted ρ) (J.g t) x:=by
  unfold M23GeneralSources.graph
  rw [map_smul]
  have hEq:(max 0 (h*t):ℝ)=h*t:=max_eq_right (mul_nonneg hh.le ht.1.le)
  let f:=J.loadLp B t
  let R:=roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) f
  have hR:R=roundPrimitiveGraphMap hn (mul_nonneg hh.le ht.1.le) f:=by
    let U:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg f
    change U ⟨max 0 (h*t),le_max_left 0 (h*t)⟩=U ⟨h*t,mul_nonneg hh.le ht.1.le⟩
    exact congrArg U (NNReal.eq hEq)
  obtain ⟨P,hP,hPB⟩:=J.round_charge_bound B
  have hBound:∀ᵐx∂round n,|ρ x*J.g t x|≤P:=by simpa only [Real.norm_eq_abs] using hPB t
  have he:roundH2Value R=ᵐ[round n]Endpoint.roundHeatPrimitive n (h*t) (fun x=>ρ x*J.g t x):=by
    rw [hR,(roundPrimitiveGraphMap_spec hn (mul_nonneg hh.le ht.1.le) f).1]
    exact round_primitive_bounded_rep hn (mul_nonneg hh.le ht.1.le) hP (J.round_charge_memLp B t) hBound
  filter_upwards [he,Lp.coeFn_smul s⁻¹ (roundH2Value R)] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]
  exact congrArg (s⁻¹*·) (P31_round_primitive_eq_integrateHeat pair (J.g t) (mul_pos hh ht.1) x)

set_option maxHeartbeats 2900000 in
theorem actual_M23_general_integrated_graph_value (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1):
    roundH2Value (∫t,J.graph B h t∂logTime T)=ᵐ[round n]Transport.projected s h T ρ J.g:=by
  obtain ⟨a,ha,hCut⟩:=J.loadLp_early B
  let ν:=(logTime T).restrict (Ioi a)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  let τ:=weighted ρ
  let G:=J.graph B h
  have hG:Integrable G (logTime T):=J.graph_integrable B hh hT
  have hEq:(∫t,G t∂logTime T)=∫t,G t∂ν:=by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    by_cases ha:t∈Ioi a
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha];simp [G,M23GeneralSources.graph,hCut t ht (le_of_not_gt ha)]
  rw [hEq,←roundH2Value.integral_comp_comm hG.integrableOn]
  obtain ⟨P,hP,hPB⟩:=J.round_charge_bound B
  let K:=s⁻¹*P
  have hK:0≤K:=mul_nonneg (inv_nonneg.mpr B.hs.le) hP
  let V(q:ℝ×Amb n):ℝ:=s⁻¹*integrateHeat (h*q.1) τ (J.g q.1) q.2
  have hVm:Measurable V:=(M20_scalar_heat_joint pair h J.gm).const_mul s⁻¹
  let g(q:ℝ×Amb n):ℝ:=max (-K) (min K (V q))
  have hg:Measurable g:=measurable_const.max (measurable_const.min hVm)
  have hgB(q:ℝ×Amb n):‖g q‖≤K:=by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (neg_le_self hK) (min_le_left _ _)⟩
  have hVB(t:ℝ)(ht:t∈Ioc 0 T)(x:Amb n)(hx:‖x‖=Real.sqrt n):‖V (t,x)‖≤K:=by
    have he:integrateHeat (h*t) τ (J.g t) x=Endpoint.roundHeatPrimitive n (h*t) (ρ*J.g t) x:=(P31_round_primitive_eq_integrateHeat pair (J.g t) (mul_pos hh.1 ht.1) x).symm
    unfold V
    rw [he,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr B.hs.le)
    have hB:∀ᵐx∂round n,|(ρ*J.g t) x|≤P:=by simpa only [Pi.mul_apply,Real.norm_eq_abs] using hPB t
    let f:=ρ*J.g t
    let ν₀:=volume.restrict (Ioo 0 (h*t))
    let _ : IsFiniteMeasure ν₀:=⟨by unfold ν₀;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo];exact ENNReal.ofReal_lt_top⟩
    have hfi:Integrable f (round n):=(J.round_charge_memLp B t).integrable (by norm_num)
    have hB':∀ᵐv∂ν₀,‖heatApply (kernel n) v f x‖≤P:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have hUp:heatApply (kernel n) v f x≤P:=
        (round_heat_apply_mono_ae hn hv.1 hx hfi (integrable_const _) (hB.mono fun y hy=>(abs_le.mp hy).2)).trans_eq
          (round_heat_apply_const hn hv.1.le hx P)
      have hLo:-P≤heatApply (kernel n) v f x:=by
        rw [←round_heat_apply_const hn hv.1.le hx (-P)]
        exact round_heat_apply_mono_ae hn hv.1 hx (integrable_const _) hfi (hB.mono fun y hy=>(abs_le.mp hy).1)
      exact abs_le.mpr ⟨hLo,hUp⟩
    unfold Endpoint.roundHeatPrimitive
    rw [intervalIntegral.integral_of_le (mul_nonneg hh.1.le ht.1.le),integral_Ioc_eq_integral_Ioo]
    change ‖∫v,heatApply (kernel n) v f x∂ν₀‖≤P
    have hN:=norm_integral_le_of_norm_le_const hB'
    unfold Measure.real ν₀ at hN
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (mul_nonneg hh.1.le ht.1.le)] at hN
    have hHH:h*t≤1:=(mul_le_of_le_one_left ht.1.le hh.2).trans (ht.2.trans hT)
    exact hN.trans (mul_le_of_le_one_right hP hHH)
  have hRep:∀ᵐt∂ν,roundH2Value (G t)=ᵐ[round n]fun x=>g (t,x):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    filter_upwards [M23_general_graph_scalar_ae B J ht hh.1,round_support n] with x hx hxS
    change roundH2Value (G t) x=g (t,x)
    rw [hx]
    change V (t,x)=g (t,x)
    unfold g
    have hB:=abs_le.mp (hVB t ht x hxS)
    rw [min_eq_right hB.2,max_eq_right hB.1]
  have hInt:Integrable (fun t=>roundH2Value (G t)) ν:=roundH2Value.integrable_comp hG.integrableOn
  have hp:=finite_time_vector_L2_integral_ae (round n) ν g hg hgB _ hInt hRep
  refine hp.trans ?_
  have hA:∀ᵐt∂ν,∀ᵐx∂round n,g (t,x)=V (t,x):=by
    filter_upwards [ae_restrict_of_ae (Comparison.ae_time T)] with t ht
    filter_upwards [round_support n] with x hx
    have hB:=abs_le.mp (hVB t ht x hx)
    unfold g;rw [min_eq_right hB.2,max_eq_right hB.1]
  have hAA:∀ᵐz∂ν.prod (round n),g z=V z:=(Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hg hVm)).mpr hA
  have hP':∀ᵐx∂round n,∀ᵐt∂ν,g (t,x)=V (t,x):=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hAA)
  filter_upwards [hP'] with x hx
  rw [integral_congr_ae hx]
  unfold V Transport.projected
  rw [integral_const_mul,←integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [Comparison.ae_time T] with t ht
  by_cases hlt:t∈Ioi a
  · rw [indicator_of_mem hlt]
  · rw [indicator_of_notMem hlt]
    obtain ⟨a',ha',hEarly⟩:=J.early B
    have he:(ρ*J.g t)=ᵐ[round n]0:=by
      filter_upwards [(J.round_charge_memLp B t).coeFn_toLp,Lp.coeFn_zero ℝ 2 (round n)] with y hy hz
      have hF:=congrArg (fun (f:RoundL2 n)=>f y) (hCut t ht (le_of_not_gt hlt))
      change J.loadLp B t y= (0 : RoundL2 n) y at hF
      exact hy.symm.trans (hF.trans hz)
    have hg0:J.g t=ᵐ[τ]0:=by
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le he, pair.2.2.1.2.1] with y hy hyS
      change ρ y*J.g t y=0 at hy
      exact (mul_eq_zero.mp hy).resolve_left (p.lower_pos.trans_le (p.lower_le y hyS)).ne'
    rw [heat_congr hg0]
    simp [integrateHeat]
end YauGap.Recovery
