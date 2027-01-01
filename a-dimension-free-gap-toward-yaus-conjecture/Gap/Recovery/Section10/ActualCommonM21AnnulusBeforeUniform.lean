module
public import Gap.Recovery.Section10.ActualCommonM21NormalTraceUniform
public import Gap.Recovery.Section10.ActualCommonM21MixedAngleTime
public import Gap.Recovery.Section10.ActualPhaseTraceTimeIntegrable
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 2000000 in
theorem actual_common_M21_annulus_before_uniform {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0, ∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s){t:ℝ}(ht:0<t)(htU:2*t≤Q.U)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1)
      {b:ℝ}(hb:b∈Ioc 0 1)
      {V g:Amb n→ℝ}(hVm:Measurable V)(hgm:Measurable g)
      {M:ℝ}(hM:0≤M)(hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc 0 M)(hgB:∀x,‖x‖=Real.sqrt n→g x∈Icc 0 M)
      (hg:∀ᵐy∂weighted ρ,0≤g y∧g y≤(centralBand c C s Q.scale t).indicator Q.weight y),
      (∫⁻x,ENNReal.ofReal (V x*roundBivectorStressQuad n A x
        (∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A g l x))∂weighted ρ)≤
        ENNReal.ofReal (D*s*b^(49/100:ℝ)/(b*t))*
          ENNReal.ofReal (∫l in b*t/2..b*t,RoundNormal.angularIHat n hn ρ A l (V∘radial n) (g∘radial n)):=by
  obtain ⟨D,hD,hTrace⟩:=actual_common_M21_normal_trace_uniform hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s p pair ι Q hs t ht htU hSmall b hb V g hVm hgm M hM hVB hgB hg
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let l:=b*t
  have hl:0<l:=mul_pos hb.1 ht
  have hle:l/2≤l:=by linarith
  let N x:=∫u in l/2..l,normalScoreVector n τ A g u x
  let U u x:=∫y,kernel n u x y*g y*roundNormalTraceAngle n A x y∂τ
  let J x:=V x*(∫u in l/2..l,U u x)
  obtain ⟨hJi,hJe⟩:=actual_mixed_angle_time_kernel hn pair hVm hgm hl hM hVB hgB
  have hJ₀:0≤ᵐ[τ] J:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    apply mul_nonneg (hVB x hx).1
    rw [intervalIntegral.integral_of_le hle]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ((half_pos hl).trans hu.1) hx hy).le (hgB y hy).1)
      (actual_phase_trace_angle_range hn pair hx hy).1
  let F:=D*s*b^(49/100:ℝ)/l
  have hF:0≤F:=by unfold F;exact div_nonneg (mul_nonneg (mul_nonneg hD hs.le) (Real.rpow_nonneg hb.1.le _)) hl.le
  have hB:∀ᵐx∂τ,V x*roundBivectorStressQuad n A x (N x)≤F*J x:=by
    filter_upwards [pair.2.2.1.2.1,hJ₀] with x hx hJ
    have hv:0<Q.scale t x:=(Q.temporal hs hx ht htU).1
    let z:=Int.log 2 (Q.scale t x/s)
    have hz:x∈dyadicBand s Q.scale z t:=⟨Int.zpow_log_le_self (by norm_num:1<(2:ℕ)) (div_pos hv hs),
      Int.lt_zpow_succ_log_self (by norm_num:1<(2:ℕ)) _⟩
    have he:=hTrace hn Q hs ht htU hSmall hb hx z hz hgm.aestronglyMeasurable hg
    have hExp:Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)≤1:=Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)) (by norm_num))
    have he':V x*roundBivectorStressQuad n A x (N x)≤F*J x*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000):=
      (mul_le_mul_of_nonneg_left he (hVB x hx).1).trans_eq (by unfold F J U l;ring)
    exact he'.trans (mul_le_of_le_one_right (mul_nonneg hF hJ) hExp)
  refine (lintegral_mono_ae (hB.mono fun x hx=>ENNReal.ofReal_le_ofReal hx)).trans ?_
  have hJi':Integrable (fun x=>F*J x) τ:=hJi.const_mul _
  rw [←ofReal_integral_eq_lintegral_ofReal hJi' (hJ₀.mono fun x hx=>mul_nonneg hF hx),integral_const_mul,hJe,ENNReal.ofReal_mul hF]
end YauGap.Recovery
