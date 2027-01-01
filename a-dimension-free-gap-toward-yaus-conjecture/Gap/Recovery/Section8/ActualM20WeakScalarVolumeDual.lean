module
public import Gap.Core.Rough.Physical
public import Gap.Core.Components.Scaled
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Rough
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
/- The weak M15 summed scalar H1 estimate for actual measurable L2 source,
with the original dual cost at the larger time t. This supplies the small
volume term of M20 when the t-dual squared integral is o(s). -/
set_option maxHeartbeats 2000000 in
theorem actual_M20_weak_scalar_volume_dual {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D>0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      {ι:Type*}{s T r:ℝ}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(hT:T≤1)(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
      {Y:ℝ→Amb n→ℝ}
      (hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
      (hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤)
      (N:ℝ→ℝ)(hN:Integrable (fun t=>(N t)^2) (logTime T))
      (hDual:∀ᵐt∂logTime T,0≤N t ∧ DualBound t (ρ*Y t) (N t)),
      let V:=Transport.projected s r T ρ Y
      ∃ dV,VolumeHOne V dV ∧
        s^2*(∫ x,V x^2+‖dV x‖^2∂round n)≤D*(∫t,(N t)^2∂logTime T):=by
  obtain ⟨D,hD,hM15⟩:=Rough.M15_sum (radius_nonneg c C)
  refine ⟨D,hD,?_⟩
  intro n hn ρ A p pair ι s T r Q B hT hr hU Y hY hBand hFin N hN hDual V
  obtain ⟨g,hG⟩:=Rough.borel_exists B hY hBand
  let W:Window (commonMovingHeatLevel Q B.hs) T r:=⟨B.hT,hT,hr,hU⟩
  have hGd:∀ᵐt∂logTime T,0≤N t ∧ DualBound (r*t) (ρ*g t) (N t):=by
    filter_upwards [hDual,hG.rep,Comparison.ae_time T] with t ht he hTime
    have hD:=ht.2.shorten (mul_pos hr.1 hTime.1) (mul_le_of_le_one_left hTime.1.le hr.2) ht.1
    refine ⟨ht.1,?_⟩
    intro f hf
    have hEq:(∫x,(ρ*g t) x*f x∂round n)=∫x,(ρ*Y t) x*f x∂round n:=by
      apply integral_congr_ae
      filter_upwards [(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le he] with x hx
      change ρ x*g t x*f x=ρ x*Y t x*f x
      rw [hx]
    rw [hEq]
    exact hD f hf
  let N₀(a:ℝ):=N (Real.exp a)
  have hN₀:Integrable (fun a=>(N₀ a)^2) (ticks T):=(time_integrable B.hT _).mp hN
  have hFits:∀ᵐa∂ticks T,fits r (input ρ g) N₀ a:=ae_ticks B.hT hGd
  obtain ⟨K,hK,hKV,hKBound⟩:=hM15 n hn (commonMovingHeatLevel Q B.hs) W (input ρ g)
    hG.input_meas (hG.square B hFin) (hG.near B) N₀ hN₀ hFits
  have hVeq:Components.value K=ᵐ[round n] fun x=>∫t,integrateHeat (r*t) (weighted ρ) (Y t) x∂logTime T:=
    hKV.trans ((hG.physical B hFin W).mono fun _ h=>h.2)
  obtain ⟨hSob,hEnergy⟩:=normalized_graph hK hVeq s
  refine ⟨s⁻¹ • Components.differential K,hSob,?_⟩
  change s^2*(∫x,(s⁻¹ • (fun x=>∫t,integrateHeat (r*t) (weighted ρ) (Y t) x∂logTime T)) x^2+
      ‖(s⁻¹ • Components.differential K) x‖^2∂round n)≤_
  rw [hEnergy,←mul_assoc,←mul_pow,mul_inv_cancel₀ B.hs.ne',one_pow,one_mul]
  rw [time_integral B.hT]
  exact hKBound
end YauGap.Recovery
