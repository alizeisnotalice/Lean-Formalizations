module
public import Gap.Recovery.Section8.ActualM20ScalarHeatAdd
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Transport Comparison Heat Rough Components Moving Selection
open scoped ENNReal Topology
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
set_option maxHeartbeats 1800000 in
theorem actual_M20_scalar_endpoint_split (B:Transport.Range Q c C T){r:ℝ}(hr:r∈Ioc 0 1)
    {Y U V:ℝ→Amb n→ℝ}(hU:Measurable (Function.uncurry U))(hV:Measurable (Function.uncurry V))
    (hUb:centralSource Q c C T U)(hVb:centralSource Q c C T V)
    (hUf:sourceCost Q T U≠⊤)(hVf:sourceCost Q T V≠⊤)
    (hSplit:∀ᵐt∂logTime T,Y t=ᵐ[weighted ρ]U t+V t):
    ∀ᵐt∂logTime T,(fun x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (Y t) x)=ᵐ[round n]
      fun x=>s⁻¹*integrateHeat (r*t) (weighted ρ) (U t) x+s⁻¹*integrateHeat (r*t) (weighted ρ) (V t) x:=by
  obtain ⟨u,hu⟩:=Rough.borel_exists B hU.aestronglyMeasurable hUb
  obtain ⟨v,hv⟩:=Rough.borel_exists B hV.aestronglyMeasurable hVb
  filter_upwards [Comparison.ae_time T,hu.rep,hv.rep,hu.source B hUf,hv.source B hVf,hSplit] with t ht huEq hvEq huS hvS he
  have huLp:MemLp (ρ*u t) 2 (round n):=by
    apply (memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul huS.meas).aestronglyMeasurable).mpr
    exact (slice_square B.hs huS (Q.weight_bounded B.hs.le).2.2).1
  have hvLp:MemLp (ρ*v t) 2 (round n):=by
    apply (memLp_two_iff_integrable_sq (pair.1.continuous.measurable.mul hvS.meas).aestronglyMeasurable).mpr
    exact (slice_square B.hs hvS (Q.weight_bounded B.hs.le).2.2).1
  have he':Y t=ᵐ[weighted ρ]u t+v t:=he.trans (huEq.symm.add hvEq.symm)
  have hb:=actual_M20_weighted_heat_add hn pair (mul_pos hr.1 ht.1) huLp hvLp
  filter_upwards [hb] with x hx
  rw [heat_congr he',←heat_congr huEq,←heat_congr hvEq,hx,mul_add]
end YauGap.Recovery
