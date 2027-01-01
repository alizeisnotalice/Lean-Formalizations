module
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusWedge
public import Gap.Recovery.Section8.ActualM23GeneralSources
public import Gap.Recovery.Section10.PhaseWedgeTime
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 3500000 in
theorem actual_M23_before_wedge_annulus_bracket {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ ι:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(Q:κ→CommonPhysicalSources hn p pair s ι)(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (B:∀i,Transport.Range (Q i) c C T){M₀:ℝ}(hM₀:0≤M₀)(J:∀i,M23GeneralSources (Q i) c C T M₀)
      (Y:κ→ℝ→Amb n→Amb n)(hY:∀i∈I,Measurable (Function.uncurry (Y i)))
      (hTan:∀i∈I,∀ᵐt∂logTime T,∀ᵐx∂round n,⟪Y i t x,x⟫_ℝ=0)
      {b:ℝ}(hb:b∈Ioc (0:ℝ) 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket I m T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity n (β*t) ρ A ((J i).v t) x (Y i t x))∂round n)≤ENNReal.ofReal M),
      recoveryBracket I m T
        (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
          (∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A ((J i).g t) l x)‖^2)∂round n)≤
        ENNReal.ofReal (M₀^2*D*s*b^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hRow⟩:=actual_M23_general_annulus_wedge hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair κ ι I m Q hs hSmall B M₀ hM₀ J Y hY hTan b hb M hM hAngle
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let ψ i:=(J i).v
  let g i:=(J i).g
  let q i β t x:=wedgeDensity n (β*t) ρ A (ψ i t) x (Y i t x)
  let a i β t:=∫⁻x,ENNReal.ofReal (q i β t x)∂round n
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let K₀:=M₀^2*D*s*b^(49/100:ℝ)/b
  have hK₀:0≤K₀:=div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  have hψm(i:κ):Measurable (Function.uncurry (ψ i)):=(J i).vm
  have hqm(i:κ)(hi:i∈I):Measurable (fun q':(ℝ×ℝ)×Amb n=>q i q'.1.1 q'.1.2 q'.2):=
    phase_wedge_density_joint pair (hψm i) (hY i hi)
  have ham(i:κ)(hi:i∈I):Measurable (Function.uncurry (a i)):=(hqm i hi).ennreal_ofReal.lintegral_prod_right'
  have hPoint(i:κ)(hi:i∈I)(t:ℝ)(ht:t∈Ioc 0 T)
      (hTan':∀ᵐx∂round n,⟪Y i t x,x⟫_ℝ=0):
      (∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x)) (∫l in b*t/2..b*t,normalScoreVector n τ A (g i t) l x)‖^2)∂round n)≤
        ENNReal.ofReal K₀*(∫⁻β,a i β t∂ν):=by
    have hSm:(C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1:=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity [hc.trans_le hcc])).trans hSmall
    have hU':2*t≤(Q i).U:=((B i).time ht).1
    let L₀:=b*t
    have hL₀:0<L₀:=mul_pos hb.1 ht.1
    let F(x:Amb n):=∫⁻β,ENNReal.ofReal (q i β t x)∂ν
    have hSwap:(∫⁻β,a i β t∂ν)=∫⁻x,F x∂round n:=by
      have harg:Measurable (fun z:ℝ×Amb n=>((z.1,t),z.2)):=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
      exact lintegral_lintegral_swap (((hqm i hi).comp harg).ennreal_ofReal).aemeasurable
    rw [hSwap,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [round_support n,hTan'] with x hx htx
    let z:=Int.log 2 ((Q i).scale t x/s)
    have hv:0<(Q i).scale t x:=((Q i).temporal hs hx ht.1 hU').1
    have hz:x∈dyadicBand s (Q i).scale z t:=⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv hs),Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
    obtain ⟨hg₂,hv₂,hv₀,hgs,hRatio⟩:=(J i).annulus_input (B i) t
    have he:=hRow hn (Q i) hs ht.1 hU' hSm hb hx z hz (Measurable.of_uncurry_left (J i).gm) hg₂
      (Measurable.of_uncurry_left (J i).vm) hv₂ hv₀ hgs (sq_nonneg M₀) hRatio (Y i t x) htx
    let a₀(l:ℝ):=wedgeDensity n l ρ A (ψ i t) x (Y i t x)
    have hψL:MemLp (ψ i t) 2 τ:=hv₂
    have haI:IntervalIntegrable a₀ volume (L₀/2) L₀:=phase_wedge_density_integrable_time hn pair (x:=x) (e:=Y i t x) (half_pos hL₀) (by linarith only [hL₀]) hψL
    have hFrac:(∫l in L₀/2..L₀,a₀ l)/L₀=(∫β in U,q i β t x)/b:=by
      have h:=intervalIntegral.smul_integral_comp_mul_right (f:=a₀) (a:=b/2) (b:=b) t
      rw [smul_eq_mul,show b/2*t=L₀/2 by unfold L₀;ring,intervalIntegral.integral_of_le (by linarith only [hb.1]:b/2≤b)] at h
      change t*(∫β in U,q i β t x)=_ at h
      rw [←h]
      unfold L₀
      field_simp [ht.1.ne',hb.1.ne']
    have hqI:Integrable (fun β=>q i β t x) ν:=by
      have h:=haI.comp_mul_right (c:=t) (by simp) (by simp)
      rw [show (L₀/2)/t=b/2 by unfold L₀;field_simp [ht.1.ne'],show L₀/t=b by unfold L₀;field_simp [ht.1.ne'],
        intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hb.1]:b/2≤b)] at h
      exact h
    have hq₀:0≤ᵐ[ν] (fun β=>q i β t x):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
      unfold q wedgeDensity
      apply integral_nonneg_of_ae
      filter_upwards [pair.2.2.1.2.1,hv₀] with y hy hv
      exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) hx hy).le hv) (roundBivectorStressQuad_nonneg_le_norm hn pair hy _).1
    have hExp:Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)≤1:=Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) (by norm_num))
    change ‖bivector (sphereBivector n x (Y i t x)) (∫l in b*t/2..b*t,normalScoreVector n τ A (g i t) l x)‖^2≤
      M₀^2*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫l in L₀/2..L₀,a₀ l)/L₀) at he
    rw [hFrac] at he
    have hqR:0≤∫β in U,q i β t x:=integral_nonneg_of_ae hq₀
    have hE: (M₀^2*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000))*((∫β in U,q i β t x)/b)≤K₀*(∫β in U,q i β t x):=by
      have hPos:0≤M₀^2*D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b):=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hb.1.le _)) (div_nonneg hqR hb.1.le)
      calc
        _=Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*(M₀^2*D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b)):=by ring
        _≤1*(M₀^2*D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b)):=mul_le_mul_of_nonneg_right hExp hPos
        _=_:=by unfold K₀;ring
    refine (ENNReal.ofReal_le_ofReal (he.trans hE)).trans_eq ?_
    rw [ENNReal.ofReal_mul hK₀,ofReal_integral_eq_lintegral_ofReal hqI hq₀]
  refine (recoveryBracket_mono_ae I m T (G:=fun i t=>ENNReal.ofReal K₀*(∫⁻β,a i β t∂ν)) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T,hTan i hi] with t ht hTan'
    exact hPoint i hi t ht hTan'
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
      exact hAngle β ⟨(half_pos hb.1).trans hβ.1,hβ.2.trans hb.2⟩
    refine (mul_le_mul' le_rfl hA).trans ?_
    have hν:ν univ=ENNReal.ofReal (b/2):=by
      unfold ν U
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
      congr 1;ring
    rw [hν,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul hK₀]
    apply ENNReal.ofReal_le_ofReal
    have he:K₀*(M*(b/2))=M₀^2*D*s*b^(49/100:ℝ)*M/2:=by unfold K₀;field_simp [hb.1.ne']
    rw [he]
    exact half_le_self (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M₀) hD) hs.le) (Real.rpow_nonneg hb.1.le _)) hM)
end YauGap.Recovery
