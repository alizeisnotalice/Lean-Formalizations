module
public import Gap.Recovery.Section10.PhaseWedgeTime
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet
public import Gap.Recovery.Section10.ActualPhaseP29NormalRow
public import Gap.Recovery.ActualPhaseP31AnnulusWedge
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
set_option maxHeartbeats 3000000 in
theorem actual_P31_wedge_annulus_bracket (j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ D≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(L:NNReal)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}(hJ:j≤J)
      (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
      (hSmall:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*T^48≤1)
      {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
      (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
      (hTan:∀i∈P.indices,∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪Y i t x,x⟫_ℝ=0)
      {b:ℝ}(hb:b∈Ioc (0:ℝ) 1){M:ℝ}(hM:0≤M)
      (hAngle:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i t x))∂round (I k).dim)≤ENNReal.ofReal M),
      let n:=(I k).dim;let τ:=weighted (I k).ρ
      recoveryBracket P.indices P.list.weight T
        (fun i t=>∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x))
          (∫l in b*t/2..b*t,normalScoreVector n τ (I k).A (ActualPhaseP18Data.phaseOscillating (P:=P) φ i t) l x)‖^2)∂round n)≤
        ENNReal.ofReal (D*(r.s k)*b^(49/100:ℝ)*M):=by
  obtain ⟨D,hD,hRow⟩:=actual_P31_annulus_score_wedge j hj c hc hK
  refine ⟨D,hD,?_⟩
  intro I B r p L Nmin J k T α hJ P hTU hSmall φ hφ hφB Y hY hTan b hb M hM hAngle n τ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let s:=r.s k
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<s:=r.scale_pos k
  let ψ i:=P.sec10Psi i
  let g i:=ActualPhaseP18Data.phaseOscillating (P:=P) φ i
  let q i β t x:=wedgeDensity n (β*t) (I k).ρ (I k).A (ψ i t) x (Y i t x)
  let a i β t:=∫⁻x,ENNReal.ofReal (q i β t x)∂round n
  let U:=Ioc (b/2) b
  let ν:=volume.restrict U
  let K₀:=D*s*b^(49/100:ℝ)/b
  have hK₀:0≤K₀:=div_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hb.1.le
  have hψm(i:ℕ):Measurable (Function.uncurry (ψ i)):=(activationEnlargement_smooth K).continuous.measurable.comp (P.ctx_measurable i)
  have hqm(i:ℕ)(hi:i∈P.indices):Measurable (fun q':(ℝ×ℝ)×Amb n=>q i q'.1.1 q'.1.2 q'.2):=
    phase_wedge_density_joint (I k).pair (hψm i) (hY i hi)
  have ham(i:ℕ)(hi:i∈P.indices):Measurable (Function.uncurry (a i)):=(hqm i hi).ennreal_ofReal.lintegral_prod_right'
  have hψBound(i:ℕ)(t:ℝ)(x:Amb n):ψ i t x∈Icc 0 1:=activationEnlargement_between K (P.ctx i t x)
  have hPoint(i:ℕ)(hi:i∈P.indices)(t:ℝ)(ht:t∈Ioc 0 T)
      (hTan':∀ᵐx∂round n,⟪Y i t x,x⟫_ℝ=0):
      (∫⁻x,ENNReal.ofReal (‖bivector (sphereBivector n x (Y i t x)) (∫l in b*t/2..b*t,normalScoreVector n τ (I k).A (g i t) l x)‖^2)∂round n)≤
        ENNReal.ofReal K₀*(∫⁻β,a i β t∂ν):=by
    have hSm:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1:=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans hSmall
    have hU':2*t≤(P.Q i).U:=by linarith only [ht.2,hTU i hi]
    let L₀:=b*t
    have hL₀:0<L₀:=mul_pos hb.1 ht.1
    let F(x:Amb n):=∫⁻β,ENNReal.ofReal (q i β t x)∂ν
    have hSwap:(∫⁻β,a i β t∂ν)=∫⁻x,F x∂round n:=by
      have harg:Measurable (fun z:ℝ×Amb n=>((z.1,t),z.2)):=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
      exact lintegral_lintegral_swap (((hqm i hi).comp harg).ennreal_ofReal).aemeasurable
    rw [hSwap,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [round_support n,hTan'] with x hx htx
    let z:=Int.log 2 ((P.Q i).scale t x/s)
    have hv:0<(P.Q i).scale t x:=((P.Q i).temporal hs hx ht.1 hU').1
    have hz:x∈dyadicBand s (P.Q i).scale z t:=⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv hs),Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
    have he:=hRow I r p L Nmin hJ P i hi t ht hU' hSm b hb x hx z hz (Y i t x) htx
      (fun y=>φ (P.list.f i y)) (hφ.comp (P.list.f_smooth i).continuous.measurable) (fun y=>hφB _)
    let a₀(l:ℝ):=wedgeDensity n l (I k).ρ (I k).A (ψ i t) x (Y i t x)
    have hψL:MemLp (ψ i t) 2 τ:=MemLp.of_bound (P.sec10Psi_measurable i t).aestronglyMeasurable 1
      (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (hψBound i t y).1];exact (hψBound i t y).2)
    have haI:IntervalIntegrable a₀ volume (L₀/2) L₀:=phase_wedge_density_integrable_time hn (I k).pair (x:=x) (e:=Y i t x) (half_pos hL₀) (by linarith only [hL₀]) hψL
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
      exact wedgeDensity_nonneg hn (I k).pair (mul_pos ((half_pos hb.1).trans hβ.1) ht.1) (fun y _=>(hψBound i t y).1) hx _
    have hExp:Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)≤1:=Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) (by norm_num))
    change ‖bivector (sphereBivector n x (Y i t x)) (∫l in b*t/2..b*t,normalScoreVector n τ (I k).A (g i t) l x)‖^2≤
      D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫l in L₀/2..L₀,a₀ l)/L₀) at he
    rw [hFrac] at he
    have hqR:0≤∫β in U,q i β t x:=integral_nonneg_of_ae hq₀
    have hE: (D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000))*((∫β in U,q i β t x)/b)≤K₀*(∫β in U,q i β t x):=by
      have hPos:0≤D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b):=mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) (div_nonneg hqR hb.1.le)
      calc
        _=Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*(D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b)):=by ring
        _≤1*(D*s*b^(49/100:ℝ)*((∫β in U,q i β t x)/b)):=mul_le_mul_of_nonneg_right hExp hPos
        _=_:=by unfold K₀;ring
    refine (ENNReal.ofReal_le_ofReal (he.trans hE)).trans_eq ?_
    rw [ENNReal.ofReal_mul hK₀,ofReal_integral_eq_lintegral_ofReal hqI hq₀]
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal K₀*(∫⁻β,a i β t∂ν)) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T,hTan i hi] with t ht hTan'
    exact hPoint i hi t ht hTan'
  · rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>∫⁻β,a i β t∂ν) (fun i hi=>((ham i hi).comp measurable_swap).lintegral_prod_right')]
    have hSwap:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻β,a i β t∂ν)=
      ∫⁻β,∑i∈P.indices,P.list.weight i*(∫⁻t,a i β t∂logTime T)∂ν:=by
      unfold recoveryBracket
      have hm(i:ℕ)(hi:i∈P.indices):Measurable (fun β=>P.list.weight i*(∫⁻t,a i β t∂logTime T)):=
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
    have hA:(∫⁻β,∑i∈P.indices,P.list.weight i*(∫⁻t,a i β t∂logTime T)∂ν)≤ENNReal.ofReal M*ν univ:=by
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
    have he:K₀*(M*(b/2))=D*s*b^(49/100:ℝ)*M/2:=by unfold K₀;field_simp [hb.1.ne']
    rw [he]
    exact half_le_self (mul_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hM)
end YauGap.Recovery
