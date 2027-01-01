module
public import Gap.Recovery.Section8.ActualM20BeforeFar
public import Gap.Recovery.Section8.ActualM20NearSlice
public import Gap.Recovery.Section8.ActualM20SmallLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 2900000 in
theorem actual_M20_before_scalar_small (B:Transport.Range Q c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))(hDual:∀ᵐt∂logTime T,0≤N t∧DualBound t (ρ*Y t) (N t)):
    (∫⁻t,∫⁻x,‖s⁻¹*integrateHeat (r*t) (weighted ρ) (Y t) x‖ₑ^2∂Q.law∂logTime T)≤
      ENNReal.ofReal (4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))/s)*ENNReal.ofReal (∫t,(N t)^2∂logTime T)+
      ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L^2))*r^(2*gainExponent))*sourceCost Q T Y:=by
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  let μ:=logTime T
  let τ:=weighted ρ
  let V t x:=integrateHeat (r*t) τ (Y t) x
  let U t x:=(M20NearTimes Q c C L x).indicator (fun t=>V t x) t
  let W t x:=if L<distBand c C s Q.scale t x then V t x else 0
  let K:=4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))
  have hK:0≤K:=by
    unfold K massConstant
    have hC:=B.hc.trans_le B.hcc
    have hB:0≤1-Real.exp (-1):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hR:0≤r^Comparison.gainExponent:=Real.rpow_nonneg hr.1.le _
    exact div_nonneg (mul_nonneg (by positivity) hR) hB
  have hNear:=actual_M20_near_slice B hr hL B' hY hBand hFin N hDual
  have hFar:=actual_M20_before_far_trace B hr hL hY.aestronglyMeasurable hBand hFin
  have hNN:(∫⁻t,∫⁻x,ENNReal.ofReal ((s⁻¹*U t x)^2)∂Q.law∂μ)≤ENNReal.ofReal (K/s)*ENNReal.ofReal (∫t,(N t)^2∂μ):=by
    have hb:(∫⁻t,∫⁻x,ENNReal.ofReal ((s⁻¹*U t x)^2)∂Q.law∂μ)≤∫⁻t,ENNReal.ofReal (K/s*(N t)^2)∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hNear] with t ht
      have ht':(∫⁻x,ENNReal.ofReal ((U t x)^2)∂Q.law)≤ENNReal.ofReal (s*K*(N t)^2):=by
        refine ht.trans_eq ?_
        congr 1;unfold K;ring
      simp_rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg (s⁻¹))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl ht').trans_eq ?_
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1;field_simp [B.hs.ne']
    refine hb.trans_eq ?_
    simp_rw [ENNReal.ofReal_mul (div_nonneg hK B.hs.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun _=>sq_nonneg _)]
  have hUm:Measurable (Function.uncurry U):=M20_near_heat_joint B r L hY
  have hM(t:ℝ):Measurable (fun x=>ENNReal.ofReal ((s⁻¹*U t x)^2)):=
    ((Measurable.of_uncurry_left hUm).const_mul s⁻¹ |>.pow_const 2).ennreal_ofReal
  have hMu:Measurable (fun t=>∫⁻x,ENNReal.ofReal ((s⁻¹*U t x)^2)∂Q.law):=(hUm.const_mul s⁻¹ |>.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hnSq(a:ℝ):‖a‖ₑ^2=ENNReal.ofReal (a^2):=by
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  have hEq(t:ℝ)(x:Amb n):ENNReal.ofReal ((s⁻¹*V t x)^2)=ENNReal.ofReal ((s⁻¹*U t x)^2)+ENNReal.ofReal ((s⁻¹*W t x)^2):=by
    by_cases hFar:L<distBand c C s Q.scale t x
    · simp [U,W,M20NearTimes,not_le.mpr hFar,hFar]
    · simp [U,W,M20NearTimes,le_of_not_gt hFar,hFar]
  have hSplit:(∫⁻t,∫⁻x,‖s⁻¹*V t x‖ₑ^2∂Q.law∂μ)=
      (∫⁻t,∫⁻x,ENNReal.ofReal ((s⁻¹*U t x)^2)∂Q.law∂μ)+(∫⁻t,∫⁻x,‖s⁻¹*W t x‖ₑ^2∂Q.law∂μ):=by
    simp_rw [hnSq]
    have hE(t:ℝ):(∫⁻x,ENNReal.ofReal ((s⁻¹*V t x)^2)∂Q.law)=(∫⁻x,ENNReal.ofReal ((s⁻¹*U t x)^2)∂Q.law)+(∫⁻x,ENNReal.ofReal ((s⁻¹*W t x)^2)∂Q.law):=by
      rw [←lintegral_add_left (hM t)]
      exact lintegral_congr (hEq t)
    simp_rw [hE]
    rw [lintegral_add_left hMu]
  rw [hSplit]
  exact add_le_add hNN hFar
end YauGap.Recovery
