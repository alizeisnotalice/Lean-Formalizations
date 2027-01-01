module
public import Gap.Recovery.Section8.ActualM20ScalarAnnulusDifference
public import Gap.Recovery.Section8.ActualM20ScalarTimeIntegrable
public import Gap.Recovery.ActualPhaseP31TransportBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Rough Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1600000 in
theorem actual_M20_scalar_annulus_integrated (B:Transport.Range Q c C T)(hT:T≤1){h β:ℝ}(hh:h∈Ioc 0 1)(hβ:β∈Ioc 0 h)(hU:2*(1+h)*T≤Q.U)
    {Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y))(hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤):
    ∀ᵐx∂round n,Integrable (fun t=>∫l in β*t..h*t,∫z,kernel n l x z•Y t z∂weighted ρ) (logTime T)∧
      s⁻¹*(∫t,(∫l in β*t..h*t,∫z,kernel n l x z•Y t z∂weighted ρ)∂logTime T)=
        Transport.projected s h T ρ Y x-Transport.projected s β T ρ Y x:=by
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  obtain ⟨U,hUm,hUe⟩:=moving_before_transport_borel (τ:=τ) hY (a:=fun t=>β*t) (l:=fun t=>h*t)
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  let P(q:ℝ×Amb n):ℝ:=integrateHeat (h*q.1) τ (Y q.1) q.2-integrateHeat (β*q.1) τ (Y q.1) q.2
  have hPm:Measurable P:=(M20_scalar_heat_joint pair h hY).sub (M20_scalar_heat_joint pair β hY)
  have hSet:MeasurableSet {q:ℝ×Amb n | P q=U q}:=measurableSet_eq_fun hPm hUm
  have hEq:∀ᵐx∂round n,∀ᵐt∂μ,P (t,x)=U (t,x):=by
    apply (Measure.ae_ae_comm hSet).mp
    filter_upwards [actual_M20_scalar_annulus_difference_at B hh hβ hY hBand hFin,Comparison.ae_time T] with t ht ht'
    filter_upwards [ht] with x hx
    exact hx.trans (hUe t (mul_le_mul_of_nonneg_right hβ.2 ht'.1.le) x).symm
  have hβ':β∈Ioc (0:ℝ) 1:=⟨hβ.1,hβ.2.trans hh.2⟩
  have hU':2*(1+β)*T≤Q.U:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hβ.2 1) (by norm_num:0≤(2:ℝ))) B.hT.le).trans hU
  filter_upwards [hEq,actual_M20_scalar_time_integrable B hT hh hU hY.aestronglyMeasurable hBand hFin,
      actual_M20_scalar_time_integrable B hT hβ' hU' hY.aestronglyMeasurable hBand hFin] with x hx hhI hβI
  have he:(fun t=>integrateHeat (h*t) τ (Y t) x-integrateHeat (β*t) τ (Y t) x)=ᵐ[μ]
      fun t=>∫l in β*t..h*t,∫z,kernel n l x z•Y t z∂τ:=by
    filter_upwards [hx,Comparison.ae_time T] with t ht ht'
    exact ht.trans (hUe t (mul_le_mul_of_nonneg_right hβ.2 ht'.1.le) x)
  refine ⟨(hhI.sub hβI).congr he,?_⟩
  change s⁻¹*(∫t,(∫l in β*t..h*t,∫z,kernel n l x z•Y t z∂τ)∂μ)=s⁻¹*(∫t,integrateHeat (h*t) τ (Y t) x∂μ)-s⁻¹*(∫t,integrateHeat (β*t) τ (Y t) x∂μ)
  rw [←integral_congr_ae he,integral_sub hhI hβI,mul_sub]
end YauGap.Recovery
