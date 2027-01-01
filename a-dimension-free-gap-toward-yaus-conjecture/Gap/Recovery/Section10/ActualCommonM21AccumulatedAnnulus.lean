module
public import Gap.Recovery.Section10.ActualCommonM21AngleMarginal
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedRow
public import Gap.Recovery.Section10.ActualCommonM21AnnulusBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_accumulated_annulus_bracket {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:κ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:Continuous f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i,Transport.Range (Q i) c C T)(J:∀i,ActualP31CommonJet (B i) f)
      {b:ℝ}(hb:b∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M),
      (∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A ((J i).val t) l x)∂logTime T))∂weighted ρ))≤
        ENNReal.ofReal (D*s*b^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hRow⟩:=actual_common_M21_accumulated_row hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair κ I m Q hs hSmall W hW hWL f hf hfB hSupp B J b hb M hM hAngle
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g i:=(J i).val
  let a i β t:=ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) (W i) (g i) β t)
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let K:=D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=div_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  have hgm (i:κ):Measurable (Function.uncurry (g i)):=(J i).measurable_val
  have ham (i:κ)(hi:i∈I):Measurable (Function.uncurry (a i)):=
    (commonM21AngleKernel_measurable pair (hW i hi).meas (hgm i)).ennreal_ofReal
  have hWeightBounds(i:κ)(hi:i∈I):
      ∃ C₁≥0,(∀x,‖x‖=Real.sqrt n→W i x∈Icc 0 C₁) ∧
      (∀t x,‖x‖=Real.sqrt n→g i t x∈Icc 0 C₁):=by
    obtain ⟨B₀,hB₀⟩:=(hW i hi).bdd
    refine ⟨max B₀ 2,by linarith only [le_max_right B₀ (2:ℝ)],?_,?_⟩
    · intro x hx
      exact ⟨(hW i hi).pos x hx,(le_abs_self _).trans ((hB₀ x hx).trans (le_max_left _ _))⟩
    · intro t x hx
      exact ⟨((J i).bounded t x).1,((J i).bounded t x).2.trans (le_max_right _ _)⟩
  let q i:=commonM21AnnulusAngle (A:=A) (ρ:=ρ) (g i) b
  have hqM(i:κ):Measurable (Function.uncurry (q i)):=commonM21AnnulusAngle_measurable pair (hgm i) b
  have hRow'(i:κ)(hi:i∈I): (∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
      (∫t,(∫l in b*t/2..b*t,normalScoreVector n τ A (g i t) l x)∂logTime T))∂τ)≤
      ENNReal.ofReal K*(∫⁻t,∫⁻β,a i β t∂ν∂logTime T):=by
    obtain ⟨C₁,hC₁,hWB,hgB⟩:=hWeightBounds i hi
    obtain ⟨N,hN,hNE,hInt⟩:=actual_common_M21_annulus_fields (B i) (J i) hb
    let Z(t:ℝ)(x:Amb n):=ENNReal.ofReal (W i x*q i t x)
    have hZm:Measurable (Function.uncurry Z):=(((hW i hi).meas.comp measurable_snd).mul (hqM i)).ennreal_ofReal
    have hLift:(∫⁻x,∫⁻t,Z t x∂logTime T∂τ)=∫⁻t,∫⁻x,Z t x∂τ∂logTime T:=
      lintegral_lintegral_swap (hZm.comp measurable_swap).aemeasurable
    have hBound: (∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
      (∫t,(∫l in b*t/2..b*t,normalScoreVector n τ A (g i t) l x)∂logTime T))∂τ)≤
      ENNReal.ofReal K*(∫⁻x,∫⁻t,Z t x∂logTime T∂τ):=by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      have hr:=hRow hn (Q i) (B i) hSmall hfB hSupp (J i) hb x hx
      have hq₀:0≤ᵐ[logTime T] (fun t=>q i t x):=by
        filter_upwards [Comparison.ae_time T] with t ht
        unfold q commonM21AnnulusAngle
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
        unfold commonM21AnglePoint
        apply integral_nonneg_of_ae
        filter_upwards [pair.2.2.1.2.1] with y hy
        exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) hx hy).le (hgB t y hy).1) (actual_phase_trace_angle_range hn pair hx hy).1
      have he:∫⁻t,Z t x∂logTime T=ENNReal.ofReal (W i x*(∫t,q i t x∂logTime T)):=by
        rw [←integral_const_mul,ofReal_integral_eq_lintegral_ofReal ((hInt x hx).2.const_mul _) (hq₀.mono fun t ht=>mul_nonneg (hWB x hx).1 ht)]
      rw [he,←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hr (hWB x hx).1).trans_eq (by unfold K;ring)
    rw [hLift] at hBound
    refine hBound.trans (mul_le_mul' le_rfl ?_)
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    exact (actual_common_M21_angle_marginal hn pair (hW i hi).meas (hgm i) hb.1 ht.1 hC₁ hWB (hgB t)).le
  have hEq(i:κ)(hi:i∈I)(β:ℝ)(hβ:β∈U):
      (∫⁻t,a i β t∂logTime T)=mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i)
        (commonScaleFactor (Q i) (fun v=>f v^2)):=by
    obtain ⟨C₁,hC₁,hWB,hgB⟩:=hWeightBounds i hi
    unfold mixedTime
    apply lintegral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    unfold a
    congr 1
    have hE:g i t=ᵐ[τ] commonM21Weight (Q i) (W i) (fun v=>f v^2) t:=by
      filter_upwards [(J i).val_eq t ht,hWL i hi] with x hx hw
      change g i t x=_ at hx
      rw [hx]
      unfold commonM21Weight commonScaleFactor
      rw [hw]
    have he:commonM21AngleKernel (A:=A) (ρ:=ρ) (W i) (g i) β t=commonM21AngleKernel (A:=A) (ρ:=ρ) (W i) (commonM21Weight (Q i) (W i) (fun v=>f v^2)) β t:=by
      unfold commonM21AngleKernel
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      congr 1
      apply integral_congr_ae
      filter_upwards [hE] with y hy
      rw [hy]
    rw [he]
    have hgM:Measurable (commonM21Weight (Q i) (W i) (fun v=>f v^2) t):=by
      -- f smooth is not necessary: its actual replacement is Borel only if f is measurable. Supplied below via hf.
      exact (hW i hi).meas.mul (hf.measurable.comp ((Measurable.of_uncurry_left ((Q i).scale_joint_measurable hs.le)).div_const s) |>.pow_const 2)
    have hgBound:∀x,‖x‖=Real.sqrt n→|commonM21Weight (Q i) (W i) (fun v=>f v^2) t x|≤C₁:=by
      intro x hx
      unfold commonM21Weight commonScaleFactor
      have hf2:f ((Q i).scale t x/s)^2≤1:=by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hfB ((Q i).scale t x/s)) 2
      rw [abs_of_nonneg (mul_nonneg (hWB x hx).1 (sq_nonneg _))]
      exact (mul_le_of_le_one_right (hWB x hx).1 hf2).trans ((hWB x hx).2)
    exact round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) (hW i hi).meas hgM
      (fun x hx=>(abs_of_nonneg (hWB x hx).1).le.trans (hWB x hx).2) hgBound
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (hRow' i hi)).trans ?_
  have hFactor:(∑i∈I,m i*(ENNReal.ofReal K*(∫⁻t,∫⁻β,a i β t∂ν∂logTime T)))=
      ENNReal.ofReal K*recoveryBracket I m T (fun i t=>∫⁻β,a i β t∂ν):=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi;ac_rfl
  rw [hFactor]
  have hSwap:recoveryBracket I m T (fun i t=>∫⁻β,a i β t∂ν)=
    ∫⁻β,∑i∈I,m i*(∫⁻t,a i β t∂logTime T)∂ν:=by
    unfold recoveryBracket
    have hm(i:κ)(hi:i∈I):Measurable (fun β=>m i*(∫⁻t,a i β t∂logTime T)):=
      measurable_const.mul (ham i hi).lintegral_prod_right'
    rw [lintegral_finsetSum _ hm]
    apply Finset.sum_congr rfl
    intro i hi
    have hmi:Measurable (fun β=>∫⁻t,a i β t∂logTime T):=(ham i hi).lintegral_prod_right'
    rw [lintegral_const_mul _ hmi]
    congr 1
    have he:Measurable (fun q:ℝ×ℝ=>a i q.2 q.1):=(ham i hi).comp measurable_swap
    exact lintegral_lintegral_swap he.aemeasurable
  rw [hSwap]
  have hA:(∫⁻β,∑i∈I,m i*(∫⁻t,a i β t∂logTime T)∂ν)≤ENNReal.ofReal M*ν univ:=by
    rw [←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    have hβ':β∈Ioc (0:ℝ) 1:=⟨(half_pos hb.1).trans hβ.1,hβ.2.trans hb.2⟩
    have he:(∑i∈I,m i*(∫⁻t,a i β t∂logTime T))=∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)):=by
      apply Finset.sum_congr rfl
      intro i hi;rw [hEq i hi β hβ]
    rw [he];exact hAngle β hβ'
  refine (mul_le_mul' le_rfl hA).trans ?_
  have hν:ν univ=ENNReal.ofReal (b/2):=by
    unfold ν U
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
    congr 1;ring
  rw [hν,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have he:K*(M*(b/2))=D*s*b^(49/100:ℝ)*M/2:=by unfold K;field_simp [hb.1.ne']
  rw [he]
  exact div_le_self (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hM) (by norm_num)
end YauGap.Recovery
