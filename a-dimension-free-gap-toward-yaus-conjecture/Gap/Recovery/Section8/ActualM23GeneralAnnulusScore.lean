module
public import Gap.Recovery.Section10.ActualRetainedPhaseAnnulusScoreUniform
public import Gap.Angular.CommonShortProjectedScore
public import Gap.Recovery.Section10.ActualWeightedProjectedScore
public import Gap.Recovery.Section10.ActualPhaseScoreIntegrability
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 2500000 in
theorem actual_M23_general_annulus_score {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0, ∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s){t:ℝ}(ht:0<t)(htU:2*t≤Q.U)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1)
      {b:ℝ}(hb:b∈Ioc 0 1){x:Amb n}(hx:‖x‖=Real.sqrt n)
      (z:ℤ)(hz:x∈dyadicBand s Q.scale z t)
      {g v:Amb n→ℝ}(hgm:Measurable g)(hg₂:MemLp g 2 (weighted ρ))
      (hvm:Measurable v)(hv₂:MemLp v 2 (weighted ρ))(hv₀:∀ᵐy∂weighted ρ,0≤v y)
      (hgs:∀ᵐy∂weighted ρ,g y≠0→0<(centralBand c C s Q.scale t).indicator Q.weight y)
      {M:ℝ}(hM:0≤M)
      (hRatio:∀ᵐy∂weighted ρ,g y^2/((centralBand c C s Q.scale t).indicator Q.weight y)≤M*v y)
      {e:Amb n⊗[ℝ]Amb n}(he:‖e‖=1),
      ‖∫l in b*t/2..b*t,lineComplement e (normalScoreVector n (weighted ρ) A g l x)‖^2≤
        M*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫l in b*t/2..b*t,∫y,kernel n l x y*v y*projectedLineGap n A e y∂weighted ρ)/(b*t)):=by
  obtain ⟨D,hD,hScore⟩:=actual_common_score_m12 hc hcc
  let D₀:=D*(1/2:ℝ)^(-(51/100:ℝ))
  refine ⟨D₀,by unfold D₀;positivity,?_⟩
  intro n hn ρ A s p pair ι Q hs t ht htU hSmall b hb x hx z hz g v hgm hg₂ hvm hv₂ hv₀ hgs M hM hRatio e he
  let τ:=weighted ρ
  let B:=centralBand c C s Q.scale t
  let W:=B.indicator Q.weight
  let l:=b*t
  let μ:=volume.restrict (Ioc (l/2) l)
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hl:0<l:=mul_pos hb.1 ht
  have hle:l/2≤l:=by linarith
  let P:=∑ i∈Q.indices,Q.c i*(Q.component i).M^4
  have hB:MeasurableSet B:=(Q.spatial hs ht (by linarith only [ht,htU]) hx).2.2.1.continuous.measurable measurableSet_Icc
  have hWm:Measurable W:=by
    unfold W
    apply Measurable.indicator _ hB
    unfold CommonPhysicalSources.weight commonWeight
    exact Finset.measurable_sum _ fun zz hi=>((continuous_posPow 4).measurable.comp
      ((Lp.stronglyMeasurable (weightedH2Value p (Q.component zz).u)).measurable.sub measurable_const)).const_mul _
  have hW₀:∀y,0≤W y:=fun y=>Set.indicator_nonneg (fun y _=>(Q.weight_bounded hs.le).1 y) _
  have hWb:∀ᵐy∂τ, W y≤P:=by
    filter_upwards [(Q.weight_bounded hs.le).2.2] with y hy
    exact (Set.indicator_le_self' (fun _ _=>(Q.weight_bounded hs.le).1 _) _).trans hy
  have hW:MemLp W 2 τ:=MemLp.of_bound hWm.aestronglyMeasurable P
    (hWb.mono fun y hy=>by rw [Real.norm_eq_abs,abs_of_nonneg (hW₀ y)];exact hy)
  let a u:=∫y,kernel n u x y*v y*projectedLineGap n A e y∂τ
  let qW u:=∫y,normalHeatScore A u x y*W y∂τ
  let N u:=lineComplement e (normalScoreVector n τ A g u x)
  obtain ⟨_,_,hNC⟩:=weak_score_time_continuous hn pair (L:=l) (half_pos hl) hx hg₂ e
  obtain ⟨haC,_,_⟩:=weak_score_time_continuous hn pair (L:=l) (half_pos hl) hx hv₂ e
  obtain ⟨_,hWC,_⟩:=weak_score_time_continuous hn pair (L:=l) (half_pos hl) hx hW e
  have ha:Integrable a μ:=(haC.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hqW:Integrable qW μ:=(hWC.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hNi:Integrable N μ:=(((lineComplement e).continuous.comp_continuousOn hNC).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ha₀:0≤ᵐ[μ] a:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,hv₀] with y hy hgy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ((half_pos hl).trans hu.1) hx hy).le hgy)
      (projectedLineGap_and_normal_CS hn pair hy he 0).1
  have hq₀:0≤ᵐ[μ] qW:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hy'
    exact mul_nonneg (div_nonneg (complement_pos hn hy hy' _) (kernel_positive hn ((half_pos hl).trans hu.1) hx hy).le) (hW₀ y)
  have hN:∀ᵐ u∂μ,‖N u‖^2≤M*a u*qW u:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu':0<u:=(half_pos hl).trans hu.1
    let J y:=kernel n u x y*projectedLineGap n A e y
    have hJ:Continuous J:=(kernel_slice hn hu' x).continuous.mul (continuous_projectedLineGap pair.2.1.continuous e)
    have hJ₀:∀ᵐy∂τ,0≤J y:=pair.2.2.1.2.1.mono fun y hy=>mul_nonneg (kernel_positive hn hu' hx hy).le (projectedLineGap_and_normal_CS hn pair hy he 0).1
    obtain ⟨P₀,hP₀⟩:=norm_ae_bounded_round pair.2.2.1.2.1 hJ.continuousOn
    have hVInt:Integrable (fun y=>M*J y*v y) τ:=by
      apply ((hv₂.integrable (by norm_num)).mul_bdd hJ.aestronglyMeasurable hP₀ |>.const_mul M).congr
      exact ae_of_all _ fun y=>by ring
    have hRInt:Integrable (fun y=>J y*(g y^2/W y)) τ:=by
      apply Integrable.mono' hVInt (((hgm.pow_const 2).div hWm).aestronglyMeasurable.mul hJ.aestronglyMeasurable |>.congr (ae_of_all _ fun y=>by change (g y^2/W y)*J y = J y*(g y^2/W y);ring))
      filter_upwards [hRatio,hJ₀] with y hy hp
      rw [Real.norm_of_nonneg (mul_nonneg hp (div_nonneg (sq_nonneg _) (hW₀ y)))]
      exact (mul_le_mul_of_nonneg_left hy hp).trans_eq (by ring)
    have hRInt':Integrable (fun y=>kernel n u x y*(g y^2/W y)*projectedLineGap n A e y) τ:=hRInt.congr (ae_of_all _ fun y=>by unfold J;ring)
    have hS:Integrable (fun y=>normalScoreEnergy n A x u y*W y) τ:=by
      convert normalHeatScore_integrable_mul hn pair hu' hx (hW.integrable (by norm_num)) using 1
      funext y; rfl
    have hPoint:=weak_weighted_projected_normalScore hn pair hu' hx hgm (hg₂.integrable (by norm_num)) hWm he
      (ae_of_all _ hW₀) hgs hRInt' hS
    have hA:(∫y,kernel n u x y*(g y^2/W y)*projectedLineGap n A e y∂τ)≤M*a u:=by
      rw [←integral_const_mul]
      apply integral_mono_ae hRInt'
      · exact hVInt.congr (ae_of_all _ fun y=>by unfold J;ring)
      · filter_upwards [hRatio,hJ₀] with y hy hp
        calc
          _=J y*(g y^2/W y):=by unfold J;ring
          _≤J y*(M*v y):=mul_le_mul_of_nonneg_left hy hp
          _=_:=by unfold J;ring
    refine hPoint.trans (mul_le_mul_of_nonneg_right hA ?_)
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hy'
    exact mul_nonneg (div_nonneg (complement_pos hn hy hy' _) (kernel_positive hn hu' hx hy).le) (hW₀ y)
  have hCS:=integral_norm_sq_le_score_product hNi (ha.const_mul M) hqW (ha₀.mono fun y hy=>mul_nonneg hM hy) hq₀ hN
  rw [integral_const_mul] at hCS
  have hLaw:Q.law.restrict B=τ.withDensity (fun y=>ENNReal.ofReal (W y)):=by
    change (τ.withDensity fun x=>ENNReal.ofReal (Q.weight x)).restrict B=_
    rw [restrict_withDensity hB,←withDensity_indicator hB]
    congr 1
    funext y
    by_cases hy:y∈B <;> simp [W,hy]
  have heq(u:ℝ):(∫y,normalHeatScore A u x y∂Q.law.restrict B)=qW u:=by
    rw [hLaw,integral_withDensity_eq_integral_toReal_smul₀ hWm.aemeasurable.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      dsimp only
      rw [ENNReal.toReal_ofReal (hW₀ y),smul_eq_mul,mul_comm]
  have hS:=hScore hn Q hs ht htU hSmall (h:=b/2) (half_pos hb.1) (by linarith only [hb.2]) hx z hz
  rw [show b/2*t=l/2 by unfold l;ring,show 2*(b/2)*t=l by unfold l;ring] at hS
  change (∫u in l/2..l,∫y,normalHeatScore A u x y∂Q.law.restrict B)≤_ at hS
  simp_rw [heq] at hS
  let E:=Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)
  have hS':(∫u,qW u∂μ)≤D*(s/t)*(b/2)^(-(51/100:ℝ))*E:=by
    rw [←intervalIntegral.integral_of_le hle]
    exact hS
  have hF:0≤∫u,a u∂μ:=integral_nonneg_of_ae ha₀
  change ‖∫u in l/2..l,N u‖^2≤M*D₀*s*b^(49/100:ℝ)*E*((∫u in l/2..l,a u)/l)
  rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
  refine hCS.trans ((mul_le_mul_of_nonneg_left hS' (mul_nonneg hM hF)).trans_eq ?_)
  let F:=∫u,a u∂μ
  change M*F*(D*(s/t)*(b/2)^(-(51/100:ℝ))*E)=M*D₀*s*b^(49/100:ℝ)*E*(F/l)
  unfold D₀ l
  rw [show b/2=b*(1/2:ℝ) by ring,Real.mul_rpow hb.1.le (by norm_num:0≤(1/2:ℝ))]
  have hp:b^(49/100:ℝ)=b^(-(51/100:ℝ))*b:=by
    calc
      _=b^(-(51/100:ℝ)+1):=by congr 1;norm_num
      _=b^(-(51/100:ℝ))*b^ (1:ℝ):=Real.rpow_add hb.1 _ _
      _=_:=by rw [Real.rpow_one]
  rw [hp]
  field_simp [hb.1.ne',ht.ne']
end YauGap.Recovery
