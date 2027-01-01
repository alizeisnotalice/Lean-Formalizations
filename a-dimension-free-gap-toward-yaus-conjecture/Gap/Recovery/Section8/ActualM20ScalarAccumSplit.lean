module
public import Gap.Recovery.Section8.ActualM20ScalarEndpointSplit
public import Gap.Recovery.Section8.ActualM20ScalarTimeIntegrable
public import Gap.Recovery.Section8.ActualM20ScalarHeatJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Transport Comparison Heat Rough Components Moving Selection
open scoped ENNReal Topology
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1600000 in
theorem actual_M20_scalar_accum_split (B:Transport.Range Q c C T)(hT:T≤1){r:ℝ}(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
    {Y U V:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hU₀:Measurable (Function.uncurry U))(hV:Measurable (Function.uncurry V))
    (hUb:centralSource Q c C T U)(hVb:centralSource Q c C T V)
    (hUf:sourceCost Q T U≠⊤)(hVf:sourceCost Q T V≠⊤)
    (hSplit:∀ᵐt∂logTime T,Y t=ᵐ[weighted ρ]U t+V t):
    Transport.projected s r T ρ Y=ᵐ[round n]Transport.projected s r T ρ U+Transport.projected s r T ρ V:=by
  let τ:=weighted ρ
  let μ:=logTime T
  let f(Y:ℝ→Amb n→ℝ)(q:ℝ×Amb n):ℝ:=s⁻¹*integrateHeat (r*q.1) τ (Y q.1) q.2
  have hYm:Measurable (f Y):=(M20_scalar_heat_joint pair r hY).const_mul s⁻¹
  have hUm:Measurable (f U):=(M20_scalar_heat_joint pair r hU₀).const_mul s⁻¹
  have hVm:Measurable (f V):=(M20_scalar_heat_joint pair r hV).const_mul s⁻¹
  have hSet:MeasurableSet {q:ℝ×Amb n| f Y q=f U q+f V q}:=measurableSet_eq_fun hYm (hUm.add hVm)
  have hEq:∀ᵐx∂round n,∀ᵐt∂μ,f Y (t,x)=f U (t,x)+f V (t,x):=
    (Measure.ae_ae_comm hSet).mp (actual_M20_scalar_endpoint_split B hr hU₀ hV hUb hVb hUf hVf hSplit)
  filter_upwards [hEq,actual_M20_scalar_time_integrable B hT hr hU hU₀.aestronglyMeasurable hUb hUf,
      actual_M20_scalar_time_integrable B hT hr hU hV.aestronglyMeasurable hVb hVf] with x hx hUI hVI
  have hE:(fun t=>integrateHeat (r*t) τ (Y t) x)=ᵐ[μ]fun t=>integrateHeat (r*t) τ (U t) x+integrateHeat (r*t) τ (V t) x:=by
    filter_upwards [hx] with t ht
    change s⁻¹*integrateHeat (r*t) τ (Y t) x=s⁻¹*integrateHeat (r*t) τ (U t) x+s⁻¹*integrateHeat (r*t) τ (V t) x at ht
    rw [←mul_add] at ht
    exact mul_left_cancel₀ (inv_ne_zero B.hs.ne') ht
  unfold Transport.projected
  change s⁻¹*(∫t,integrateHeat (r*t) τ (Y t) x∂μ)=s⁻¹*(∫t,integrateHeat (r*t) τ (U t) x∂μ)+s⁻¹*(∫t,integrateHeat (r*t) τ (V t) x∂μ)
  rw [integral_congr_ae hE,integral_add hUI hVI,mul_add]
end YauGap.Recovery
