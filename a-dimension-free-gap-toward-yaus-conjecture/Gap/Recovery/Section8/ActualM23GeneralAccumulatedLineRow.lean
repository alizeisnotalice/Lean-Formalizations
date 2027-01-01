module
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusFields
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusScore
public import Gap.Recovery.Section8.ActualM23GeneralLineFields
public import Gap.Recovery.Section10.ActualCommonM21AngleFields
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 2700000 in
theorem actual_M23_general_accumulated_line_row {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)(B:Transport.Range Q c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      {M:ℝ}(J:M23GeneralSources Q c C T M)
      {b:ℝ}(hb:b∈Ioc 0 1)(x:Amb n)(hx:‖x‖=Real.sqrt n)(e:RoundBivector n)(he:‖e‖=1),
      ‖lineComplement e (∫t,(∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A (J.g t) l x)∂logTime T)‖^2≤
        M^2*D*s*b^(49/100:ℝ)/b*(∫t,M23LineAngle (A:=A) (ρ:=ρ) J.v b t x e∂logTime T):=by
  obtain ⟨D,hD,hTrace⟩:=actual_M23_general_annulus_score hc hcc
  refine ⟨commonM21Residence*D,mul_nonneg commonM21Residence_nonneg hD,?_⟩
  intro n hn ρ A s T p pair ι Q B hSmall M J b hb x hx e he
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let g:=J.g
  let v:=J.v
  let d(t:ℝ):=commonM21Gaussian s (Q.scale t x)
  let K:=M^2*D*s*b^(49/100:ℝ)/b
  have hK:0≤K:=by unfold K;exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) hD) B.hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  let q(t:ℝ):=M23LineAngle (A:=A) (ρ:=ρ) v b t x e
  obtain ⟨N,hN,hNe,hNI⟩:=actual_M23_general_annulus_fields B J hb
  have hNI':Integrable (fun t=>N (t,x)) μ:=(hNI x hx).1
  have hQI:Integrable q μ:=M23LineAngle_integrable B J hb x hx e he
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
    unfold q M23LineAngle
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    unfold weakMovingHeatedAngle
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,J.vdom t] with y hy hv
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) hx hy).le hv.1) (projectedLineGap_and_normal_CS hn pair hy he 0).1
  have hPoint:∀ᵐt∂μ,‖lineComplement e (N (t,x))‖^2≤d t*(K*q t):=by
    filter_upwards [Comparison.ae_time T,hq₀] with t ht hq
    have hv:0<Q.scale t x:=(Q.temporal B.hs hx ht.1 (B.time ht).1).1
    let z:=Int.log 2 (Q.scale t x/s)
    have hz:x∈dyadicBand s Q.scale z t:=⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv B.hs),Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
    have hSm:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1:=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity [hc.trans_le hcc])).trans hSmall
    obtain ⟨hg₂,hv₂,hv₀,hgs,hRatio⟩:=J.annulus_input B t
    have hAnn:=hTrace hn Q B.hs ht.1 (B.time ht).1 hSm hb hx z hz (Measurable.of_uncurry_left J.gm) hg₂
      (Measurable.of_uncurry_left J.vm) hv₂ hv₀ hgs (sq_nonneg M) hRatio he
    rw [hNe t ht.1 x]
    have ht_int:IntegrableOn (fun ℓ=>normalScoreVector n τ A (g t) ℓ x) (Ioc (b*t/2) (b*t)):=by
      obtain ⟨_,_,hNC⟩:=weak_score_time_continuous hn pair (L:=b*t) (half_pos (mul_pos hb.1 ht.1)) hx hg₂ e
      exact (hNC.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hCLM:lineComplement e (∫ℓ in b*t/2..b*t,normalScoreVector n τ A (g t) ℓ x)=
      ∫ℓ in b*t/2..b*t,lineComplement e (normalScoreVector n τ A (g t) ℓ x):=by
      rw [intervalIntegral.integral_of_le (by linarith only [mul_nonneg hb.1.le ht.1.le]),
        intervalIntegral.integral_of_le (by linarith only [mul_nonneg hb.1.le ht.1.le])]
      exact ((lineComplement e).integral_comp_comm ht_int).symm
    rw [hCLM]
    let a(l:ℝ):=∫y,kernel n l x y*v t y*projectedLineGap n A e y∂τ
    have hFrac:(∫l in b*t/2..b*t,a l)/(b*t)=q t/b:=by
      have hScale:=intervalIntegral.smul_integral_comp_mul_right (f:=a) (a:=b/2) (b:=b) t
      rw [smul_eq_mul,show b/2*t=b*t/2 by ring] at hScale
      unfold q M23LineAngle
      have hb':b/2≤b:=by linarith only [hb.1]
      rw [intervalIntegral.integral_of_le hb'] at hScale
      change t*(∫β in Ioc (b/2) b, weakMovingHeatedAngle n τ A (v t) (β*t) x e)=_ at hScale
      rw [←hScale]
      field_simp [ht.1.ne',hb.1.ne'] <;> rfl
    change _≤M^2*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫l in b*t/2..b*t,a l)/(b*t)) at hAnn
    rw [hFrac] at hAnn
    refine hAnn.trans ?_
    have hE:=commonM21_gaussian_dyadic B.hs hv z hz
    change _ ≤ commonM21Gaussian s (Q.scale t x)*(K*q t)
    unfold K
    have hCoeff:0≤M^2*D*s*b^(49/100:ℝ)*(q t/b):=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) hD) B.hs.le) (Real.rpow_nonneg hb.1.le _)) (div_nonneg hq hb.1.le)
    calc
      _=Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*(M^2*D*s*b^(49/100:ℝ)*(q t/b)):=by ring
      _≤commonM21Gaussian s (Q.scale t x)*(M^2*D*s*b^(49/100:ℝ)*(q t/b)):=mul_le_mul_of_nonneg_right hE hCoeff
      _=_:=by ring
  have hPoint' : ∀ᵐt∂μ,‖lineComplement e (N (t,x))‖^2≤(1:ℝ)^2*d t*(K*q t):=hPoint.mono fun _ h=>by simpa using h
  have hMain:=projected_score_integral_sq μ (by norm_num:0≤(1:ℝ)) hdI (hQI.const_mul K) (hd₀.mono fun _ h=>h.le) (hq₀.mono fun t ht=>mul_nonneg hK ht) hPoint'
  rw [(lineComplement e).integral_comp_comm hNI'] at hMain
  simp only [one_pow,one_mul] at hMain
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
