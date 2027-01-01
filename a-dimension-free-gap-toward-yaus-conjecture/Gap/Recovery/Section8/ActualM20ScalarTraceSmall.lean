module
public import Gap.Recovery.Section8.ActualM20NearTrace
public import Gap.Recovery.Section8.ActualM20FarTrace
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1500000 in
theorem actual_M20_scalar_trace_small (B:Transport.Range Q c C T){r L:ℝ}(hr:r∈Ioc 0 1)(hL:0≤L)
    (B':Transport.Range Q (c*Real.exp (-L)) (C*Real.exp L) T)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
    (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))(hDual:∀ᵐ t∂logTime T,0≤N t∧DualBound t (ρ*Y t) (N t)):
    (∫⁻x,‖Transport.projected s r T ρ Y x‖ₑ^2∂Q.law)≤
      2*(ENNReal.ofReal (M20NearConstant c C r L/s)*ENNReal.ofReal (∫t,(N t)^2∂logTime T)+
      ENNReal.ofReal (transportConstant C*(Real.exp (-(Comparison.rate*L^2))*residence c C)*r^(2*gainExponent))*sourceCost Q T Y):=by
  let _ : IsFiniteMeasure Q.law:=law_finite Q B.hs.le
  let μ:=logTime T
  let P:=Transport.projected s r T ρ Y
  let U:=M20NearValue Q c C T r L Y
  let V:=M20FarValue Q c C T r L Y
  have hU:=actual_M20_near_trace B hr hL B' hY hBand hFin N hN hDual
  have hV:=M20_far_trace B hr hL hY.aestronglyMeasurable hBand hFin
  have hEq:∀ᵐx∂Q.law,P x=U x+V x:=by
    filter_upwards [(M20_trace B hr hY.aestronglyMeasurable hBand hFin).1] with x hx
    let f t:=integrateHeat (r*t) (weighted ρ) (Y t) x
    let E:=M20NearTimes Q c C L x
    have hE:=M20NearTimes_measurable B L x
    have he: (fun t=>if L<distBand c C s Q.scale t x then f t else 0)=Eᶜ.indicator f:=by
      funext t
      by_cases h:L<distBand c C s Q.scale t x
      · simp [E,M20NearTimes,h,not_le.mpr h]
      · simp [E,M20NearTimes,h,le_of_not_gt h]
    unfold P U V Transport.projected M20NearValue M20FarValue
    change s⁻¹*(∫t,f t∂μ)=s⁻¹*(∫t in E,f t∂μ)+s⁻¹*(∫t,(if L<distBand c C s Q.scale t x then f t else 0)∂μ)
    rw [he,integral_indicator hE.compl,←mul_add,integral_add_compl hE hx]
  have hUm:Measurable U:=by
    let F(q:ℝ×Amb n):ℝ:=(M20NearTimes Q c C L q.2).indicator (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) q.2) q.1
    have hF:Measurable F:=M20_near_heat_joint B r L hY
    have hE:(fun x=>∫t,F (t,x)∂μ)=fun x=>∫t in M20NearTimes Q c C L x,integrateHeat (r*t) (weighted ρ) (Y t) x∂μ:=by
      funext x; rw [←integral_indicator (M20NearTimes_measurable B L x)]
    rw [show U=(fun x=>s⁻¹*(∫t,F (t,x)∂μ)) from funext (fun x=>by unfold U M20NearValue;rw [congrFun hE x]) ]
    exact (hF.stronglyMeasurable.integral_prod_left'.measurable).const_mul _
  have hVm:Measurable V:=by
    let F(q:ℝ×Amb n):ℝ:=integrateHeat (r*q.1) (weighted ρ) (Y q.1) q.2
    let Z(q:ℝ×Amb n):ℝ:=(M20NearTimes Q c C L q.2).indicator (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) q.2) q.1
    have hF:Measurable F:=M20_scalar_heat_joint pair r hY
    have hZ:Measurable Z:=M20_near_heat_joint B r L hY
    have he: (fun q:ℝ×Amb n=>if L<distBand c C s Q.scale q.1 q.2 then F q else 0)=F-Z:=by
      funext q
      by_cases h:L<distBand c C s Q.scale q.1 q.2
      · simp [F,Z,M20NearTimes,h,not_le.mpr h]
      · simp [F,Z,M20NearTimes,h,le_of_not_gt h]
    have hW:Measurable (fun q:ℝ×Amb n=>if L<distBand c C s Q.scale q.1 q.2 then F q else 0):=by rw [he];exact hF.sub hZ
    exact hW.stronglyMeasurable.integral_prod_left'.measurable.const_mul _
  have hCost:(∫⁻x,‖P x‖ₑ^2∂Q.law)≤2*((∫⁻x,ENNReal.ofReal ((U x)^2)∂Q.law)+(∫⁻x,‖V x‖ₑ^2∂Q.law)):=by
    rw [←lintegral_add_left ((hUm.pow_const 2).ennreal_ofReal),←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [hEq] with x hx
    rw [hx,←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs,Real.norm_eq_abs,sq_abs]
    have he:ENNReal.ofReal (2*((U x)^2+(V x)^2))=2*(ENNReal.ofReal ((U x)^2)+ENNReal.ofReal ((V x)^2)):=by
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_ofNat]
    rw [←he]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (U x-V x)])
  exact hCost.trans (mul_le_mul' le_rfl (add_le_add hU hV))
end YauGap.Recovery
