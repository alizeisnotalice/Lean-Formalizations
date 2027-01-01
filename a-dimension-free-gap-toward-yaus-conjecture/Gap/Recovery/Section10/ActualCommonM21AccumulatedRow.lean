module
public import Gap.Recovery.Section10.ActualCommonM21AnnulusFields
public import Gap.Recovery.Section10.ActualCommonM21AngleFields
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 2700000 in
theorem actual_common_M21_accumulated_row {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(B:Transport.Range Q c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      {f:ℝ→ℝ}(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)(J:ActualP31CommonJet B f)
      {b:ℝ}(hb:b∈Ioc 0 1)(x:Amb n)(hx:‖x‖=Real.sqrt n),
      roundBivectorStressQuad n A x (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.val t) l x)∂logTime T)≤
        D*s*b^(49/100:ℝ)/b*(∫t,commonM21AnnulusAngle (A:=A) (ρ:=ρ) J.val b t x∂logTime T):=by
  obtain ⟨D,hD,hTrace⟩:=actual_common_M21_normal_trace_uniform hc hcc
  refine ⟨commonM21Residence*D,mul_nonneg commonM21Residence_nonneg hD,?_⟩
  intro n hn ρ A s T p pair Q B hSmall f hfB hSupp J b hb x hx
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g:=J.val
  let d(t:ℝ):=commonM21Gaussian s (Q.scale t x)
  let K:=D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=by unfold K;exact div_nonneg (mul_nonneg (mul_nonneg hD B.hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  let q(t:ℝ):=commonM21AnnulusAngle (A:=A) (ρ:=ρ) g b t x
  obtain ⟨N,hN,hNe,hNI⟩:=actual_common_M21_annulus_fields B J hb
  have hNI':Integrable (fun t=>N (t,x)) μ:=(hNI x hx).1
  have hQI:Integrable q μ:=(hNI x hx).2
  have hd₀:∀ᵐt∂μ,0<d t:=ae_of_all _ fun t=>commonM21Gaussian_pos _ _
  have hdB:=commonM21_gaussian_residence Q B.hs B.hT B.hU hx
  have hdM:Measurable d:=(commonM21Gaussian_measurable s).comp (Measurable.of_uncurry_right (Q.scale_joint_measurable B.hs.le))
  have hdI:Integrable d μ:=by
    refine ⟨hdM.aestronglyMeasurable,(hasFiniteIntegral_iff_norm d).mpr ?_⟩
    have he:(∫⁻t,ENNReal.ofReal ‖d t‖∂μ)=∫⁻t,ENNReal.ofReal (d t)∂μ:=by apply lintegral_congr;intro t;rw [Real.norm_of_nonneg (commonM21Gaussian_pos _ _).le]
    rw [he]
    exact hdB.trans_lt ENNReal.ofReal_lt_top
  have hdR:(∫t,d t∂μ)≤commonM21Residence:=
    (ENNReal.ofReal_le_ofReal_iff commonM21Residence_nonneg).mp ((ofReal_integral_eq_lintegral_ofReal hdI (hd₀.mono fun _ h=>h.le)).le.trans hdB)
  have hq₀:0≤ᵐ[μ]q:=by
    filter_upwards [Comparison.ae_time T] with t ht
    unfold q commonM21AnnulusAngle
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    unfold commonM21AnglePoint
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) hx hy).le (J.bounded t y).1) (actual_phase_trace_angle_range hn pair hx hy).1
  have hgDom(t:ℝ)(ht:t∈Ioc 0 T):∀ᵐ y∂τ,0≤g t y∧g t y≤(centralBand c C s Q.scale t).indicator Q.weight y:=by
    filter_upwards [J.val_eq t ht] with y hy
    have hW:0≤Q.weight y:=(Q.weight_bounded B.hs.le).1 y
    refine ⟨(J.bounded t y).1,?_⟩
    change g t y=_ at hy
    rw [hy]
    by_cases hBand:y∈centralBand c C s Q.scale t
    · rw [indicator_of_mem hBand]
      exact mul_le_of_le_one_right hW (by simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hfB (Q.scale t y/s)) 2)
    · rw [indicator_of_notMem hBand]
      have he:commonScaleFactor Q f t y=0:=by
        unfold commonScaleFactor
        by_contra he
        have h:=hSupp _ he
        exact hBand ⟨(le_div_iff₀ B.hs).mp h.1,(div_le_iff₀ B.hs).mp h.2⟩
      rw [he,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have hPoint:∀ᵐt∂μ,roundBivectorStressQuad n A x (N (t,x))≤d t*(K*q t):=by
    filter_upwards [Comparison.ae_time T,hq₀] with t ht hq
    have hv:0<Q.scale t x:=(Q.temporal B.hs hx ht.1 (B.time ht).1).1
    let z:=Int.log 2 (Q.scale t x/s)
    have hz:x∈dyadicBand s Q.scale z t:=⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv B.hs),Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
    have hSm:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1:=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity [hc.trans_le hcc])).trans hSmall
    have he:=hTrace hn Q B.hs ht.1 (B.time ht).1 hSm hb hx z hz (Measurable.of_uncurry_left J.measurable_val).aestronglyMeasurable (hgDom t ht)
    rw [hNe t ht.1 x]
    let a(l:ℝ):=∫y,kernel n l x y*g t y*roundNormalTraceAngle n A x y∂τ
    have hFrac:(∫l in b*t/2..b*t,a l)/(b*t)=q t/b:=by
      have hScale:=intervalIntegral.smul_integral_comp_mul_right (f:=a) (a:=b/2) (b:=b) t
      rw [smul_eq_mul,show b/2*t=b*t/2 by ring] at hScale
      unfold q commonM21AnnulusAngle
      have hb':b/2≤b:=by linarith only [hb.1]
      rw [intervalIntegral.integral_of_le hb'] at hScale
      change t*(∫β in Ioc (b/2) b, commonM21AnglePoint (A:=A) (ρ:=ρ) g β t x)=_ at hScale
      rw [←hScale]
      field_simp [ht.1.ne',hb.1.ne']
    change _≤D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫l in b*t/2..b*t,a l)/(b*t)) at he
    rw [hFrac] at he
    refine he.trans ?_
    have hE:=commonM21_gaussian_dyadic B.hs hv z hz
    change _ ≤ commonM21Gaussian s (Q.scale t x)*(K*q t)
    unfold K
    have hCoeff:0≤D*s*b^(49/100:ℝ)*(q t/b):=mul_nonneg (mul_nonneg (mul_nonneg hD B.hs.le) (Real.rpow_nonneg hb.1.le _)) (div_nonneg hq hb.1.le)
    calc
      _=Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*(D*s*b^(49/100:ℝ)*(q t/b)):=by ring
      _≤commonM21Gaussian s (Q.scale t x)*(D*s*b^(49/100:ℝ)*(q t/b)):=mul_le_mul_of_nonneg_right hE hCoeff
      _=_:=by ring
  have hMain:=phase_normal_time_cauchy hn pair hx hNI' hdI (hQI.const_mul K) hd₀ (hq₀.mono fun t ht=>mul_nonneg hK ht) hPoint
  have hEq:(∫t,N (t,x)∂μ)=∫t,(∫l in b*t/2..b*t,normalScoreVector n τ A (g t) l x)∂μ:=by
    apply integral_congr_ae
    filter_upwards [Comparison.ae_time T] with t ht
    exact hNe t ht.1 x
  rw [hEq,integral_const_mul] at hMain
  refine hMain.trans ?_
  calc
    _≤commonM21Residence*(K*(∫t,q t∂μ)):=mul_le_mul_of_nonneg_right hdR (mul_nonneg hK (integral_nonneg_of_ae hq₀))
    _=_:=by unfold K;ring
end YauGap.Recovery
