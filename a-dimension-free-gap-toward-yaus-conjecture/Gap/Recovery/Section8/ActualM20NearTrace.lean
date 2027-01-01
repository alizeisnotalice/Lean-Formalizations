module
public import Gap.Recovery.Section8.ActualM20NearSlice
public import Gap.Recovery.Section8.M20OverlapCauchy
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
def M20NearValue (Q:CommonPhysicalSources hn p pair s ι)(c C T r L:ℝ)(Y:ℝ→Amb n→ℝ)(x:Amb n):ℝ:=
  s⁻¹*(∫t in M20NearTimes Q c C L x,integrateHeat (r*t) (weighted ρ) (Y t) x∂logTime T)

def M20NearConstant (c C r L:ℝ):ℝ:=4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))*
  (Real.exp (Comparison.rate*L^2)*residence c C)

set_option maxHeartbeats 2100000 in
theorem actual_M20_near_trace (B:Transport.Range Q c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))(hDual:∀ᵐ t∂logTime T,0≤N t∧DualBound t (ρ*Y t) (N t)):
    (∫⁻x,ENNReal.ofReal ((M20NearValue Q c C T r L Y x)^2)∂Q.law)≤
      ENNReal.ofReal (M20NearConstant c C r L/s)*ENNReal.ofReal (∫t,(N t)^2∂logTime T):=by
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  let μ:=logTime T
  let f t x:=integrateHeat (r*t) (weighted ρ) (Y t) x
  let E x:=M20NearTimes Q c C L x
  let K:=Real.exp (Comparison.rate*L^2)*residence c C
  let D:=4*(s*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1)))
  have hK:0≤K:=mul_nonneg (Real.exp_nonneg _) (residence_nonneg B.hc B.hcc)
  have hD:0≤D:=by
    have hDen:0≤1-Real.exp (-1):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hs:=B.hs;have hC:=B.hc.trans_le B.hcc;have hr₀:=hr.1
    unfold D massConstant
    positivity
  have hQ:(∫⁻t,∫⁻x,ENNReal.ofReal (((E x).indicator (fun t=>f t x) t)^2)∂Q.law∂μ)≤
    ENNReal.ofReal D*ENNReal.ofReal (∫t,(N t)^2∂μ):=by
    rw [ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun _=>sq_nonneg _),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [actual_M20_near_slice B hr hL B' hY hBand hFin N hDual] with t ht
    exact (ht.trans_eq (ENNReal.ofReal_mul hD))
  have hQfin:(∫⁻t,∫⁻x,ENNReal.ofReal (((E x).indicator (fun t=>f t x) t)^2)∂Q.law∂μ)≠⊤:=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hQ
  have hOcc:∀ᵐx∂Q.law,μ (E x)≤ENNReal.ofReal K:=(law_support Q).mono fun x hx=>M20_near_residence B hL hx
  have hNear:=M20_overlap_cauchy Q.law μ E (M20NearTimes_measurable B L) f (M20_near_heat_joint B r L hY) hK hOcc hQfin
  unfold M20NearValue
  simp_rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg (s⁻¹))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (hNear.trans (mul_le_mul' le_rfl hQ))).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg (s⁻¹)),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg (s⁻¹)) hK)]
  congr 1
  unfold D K M20NearConstant
  field_simp [B.hs.ne']
end YauGap.Recovery
