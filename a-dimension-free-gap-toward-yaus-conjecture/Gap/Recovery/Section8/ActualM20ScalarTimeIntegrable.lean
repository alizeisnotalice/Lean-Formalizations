module
public import Gap.Recovery.Section8.ActualM20WeakScalarVolume
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Rough
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
theorem actual_M20_scalar_time_integrable (B:Transport.Range Q c C T)(hT:T≤1){r:ℝ}(hr:r∈Ioc 0 1)(hU:2*(1+r)*T≤Q.U)
    {Y:ℝ→Amb n→ℝ}(hY:AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hBand:centralSource Q c C T Y)(hFin:sourceCost Q T Y≠⊤):
    ∀ᵐx∂round n,Integrable (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) x) (logTime T):=by
  obtain ⟨g,hG⟩:=Rough.borel_exists B hY hBand
  let W:Window (commonMovingHeatLevel Q B.hs) T r:=⟨B.hT,hT,hr,hU⟩
  exact (hG.physical B hFin W).mono fun _ h=>h.1
end YauGap.Recovery
