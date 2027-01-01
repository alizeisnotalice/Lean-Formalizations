module
public import Gap.Recovery.Section10.ActualCommonM21AnnulusBeforeUniform
public import Gap.Recovery.Section10.ActualCommonM21AnnulusFraction
public import Gap.Recovery.Section10.ActualM13SelectedTail
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_annulus_bracket {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι κ:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hT:∀i∈I,2*T≤(Q i).U)(hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:κ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfB:∀v,f v∈Icc 0 1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      {b:ℝ}(hb:b∈Ioc 0 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) f))≤ENNReal.ofReal M),
      recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (commonM21Weight (Q i) (W i) f t) l x))∂weighted ρ)≤
        ENNReal.ofReal (D*s*b^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hAnn⟩:=actual_common_M21_annulus_before_uniform hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair ι κ I m Q hs hT hSmall W hW hWL f hf hfB hSupp b hb M hM hAngle
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g i:=commonM21Weight (Q i) (W i) f
  let a i β t:=ENNReal.ofReal (commonM21AngleKernel (A:=A) (ρ:=ρ) (W i) (g i) β t)
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let K:=D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=div_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  have hgm (i:κ)(hi:i∈I):Measurable (Function.uncurry (g i)):=
    commonM21Weight_measurable (Q i) hs (hW i hi).meas hf
  have ham (i:κ)(hi:i∈I):Measurable (Function.uncurry (a i)):=
    (commonM21AngleKernel_measurable pair (hW i hi).meas (hgm i hi)).ennreal_ofReal
  have hWeightBounds(i:κ)(hi:i∈I):
      ∃ C₁≥0,(∀x,‖x‖=Real.sqrt n→W i x∈Icc 0 C₁) ∧
      (∀t x,‖x‖=Real.sqrt n→g i t x∈Icc 0 C₁):=by
    obtain ⟨B,hB⟩:=(hW i hi).bdd
    refine ⟨max B 0,le_max_right _ _,?_,?_⟩
    · intro x hx
      exact ⟨(hW i hi).pos x hx,(le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))⟩
    · intro t x hx
      have hW₀:0≤W i x:=(hW i hi).pos x hx
      unfold g commonM21Weight commonScaleFactor
      exact ⟨mul_nonneg hW₀ (hfB _).1,(mul_le_of_le_one_right hW₀ (hfB _).2).trans
        ((le_abs_self _).trans ((hB x hx).trans (le_max_left _ _)))⟩
  have hPoint(i:κ)(hi:i∈I)(t:ℝ)(ht:t∈Ioc 0 T):
      (∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
        (∫l in b*t/2..b*t,normalScoreVector n τ A (g i t) l x))∂τ)≤
        ENNReal.ofReal K*(∫⁻β,a i β t∂ν):=by
    obtain ⟨C₁,hC₁,hWB,hgB⟩:=hWeightBounds i hi
    have hSm:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1:=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity [hc.trans_le hcc])).trans hSmall
    have hRow:=hAnn hn (Q i) hs ht.1 (by linarith only [ht.2,hT i hi]) hSm hb
      (hW i hi).meas (Measurable.of_uncurry_left (hgm i hi)) hC₁ hWB (hgB t)
      (commonM21Weight_dom (Q i) hs (hW i hi) (hWL i hi) hfB hSupp t)
    have he:=actual_common_M21_annulus_fraction hn pair (hW i hi).meas (hgm i hi) ht.1 hb.1 hC₁ hWB (hgB t)
    refine hRow.trans_eq ?_
    rw [he,←mul_assoc,←ENNReal.ofReal_mul (by positivity [hD,hs.le,hb.1,ht.1])]
    congr 1
    unfold K
    field_simp [hb.1.ne',ht.1.ne']
  have hEq(i:κ)(hi:i∈I)(β:ℝ)(hβ:β∈U):
      (∫⁻t,a i β t∂logTime T)=mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i)
        (commonScaleFactor (Q i) f):=by
    obtain ⟨C₁,hC₁,hWB,hgB⟩:=hWeightBounds i hi
    unfold mixedTime
    apply lintegral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    unfold a
    congr 1
    exact round_normal_trace_angle_kernel_eq_angularIHat_borel hn pair
      (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) (hW i hi).meas (Measurable.of_uncurry_left (hgm i hi))
      (fun x hx=>(abs_of_nonneg (hWB x hx).1).le.trans (hWB x hx).2)
      (fun x hx=>(abs_of_nonneg (hgB t x hx).1).le.trans (hgB t x hx).2)
  refine (recoveryBracket_mono_ae I m T (G:=fun i t=>ENNReal.ofReal K*(∫⁻β,a i β t∂ν)) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    exact hPoint i hi t ht
  · rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>∫⁻β,a i β t∂ν) (fun i hi=>((ham i hi).comp measurable_swap).lintegral_prod_right')]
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
      have he:(∑i∈I,m i*(∫⁻t,a i β t∂logTime T))=∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) f):=by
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
