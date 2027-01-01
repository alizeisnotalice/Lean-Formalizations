module
public import Gap.Paper.PositiveTraceSmoothedMeasure

@[expose] public noncomputable section
namespace YauGap.Paper
open Filter MeasureTheory Set Geometry Selection Endpoint Heat Recovery Moving
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n:ℕ}

/-- The original bound on the heated physical positive weighted measure
with the unchanged constant. -/
theorem lemma_9_3_smoothed_weak_scalar (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l u q:ℝ}
    (hs:0<s)(hl:0<l)(hu:0<u)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→ℝ}{dY:Amb n→Amb n}(hY:VolumeHOne Y dY):
    Integrable (fun x=>heatApply (kernel n) u (ρ*V) x*(Y x)^2) (round n) ∧
      (∫x,heatApply (kernel n) u (ρ*V) x*(Y x)^2∂round n)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*(Y x)^2+‖dY x‖^2∂round n):=by
  have hF:Integrable (ρ*V) (round n):=integrable_densityTimes pair hV
  have hF0:0≤ᵐ[round n] (ρ*V):=by
    filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hV0] with x hx h
    exact mul_nonneg (pair.2.2.2 x hx).1.le h
  have hFw:Integrable (heatApply (kernel n) u (ρ*V)) (round n):=
    round_integrable_of_continuous (round_heatApply_smooth_integrable hn hu hF).continuous
  have hFw0:0≤ᵐ[round n] (heatApply (kernel n) u (ρ*V)):=
    (round_support n).mono fun x hx=>round_heat_apply_nonnegative_ae hn hu hx hF0
  have hQ:∀ᵐx∂round n,positiveHeatPrimitive n l (heatApply (kernel n) u (ρ*V)) x≤ENNReal.ofReal (s*q):=
    (round_support n).mono fun x hx=>positiveHeatPrimitive_smoothed_le hn hl hu hF hF0 hHeat hx
  exact round_weak_single_time_trace hn hFw hFw0 hY hl (mul_nonneg hs.le hq) hQ

/-- M37 on every finite list of scalar Euclidean components: the
constant is independent of the number of components and applies also
to the two real components of a complex scalar. -/
theorem lemma_9_3_finite_components.{u} (hn:0<n){ρ V:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A){s l q:ℝ}
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {ι:Type u}(I:Finset ι)(Y:ι→Amb n→ℝ)(dY:ι→Amb n→Amb n)
    (hY:∀i∈I,VolumeHOne (Y i) (dY i)):
    Integrable (fun x=>V x*(∑i∈I,(Y i x)^2)) (weighted ρ) ∧
      (∫x,V x*(∑i∈I,(Y i x)^2)∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∑i∈I,∫x,l⁻¹*(Y i x)^2+‖dY i x‖^2∂round n):=by
  classical
  have hE i hi:=lemma_9_3_weak_scalar hn p pair hs hl hq hV hV0 hHeat (hY i hi)
  have hEq:(fun x=>V x*(∑i∈I,(Y i x)^2))=fun x=>∑i∈I,V x*(Y i x)^2:=by
    funext x
    rw [Finset.mul_sum]
  rw [hEq]
  refine ⟨integrable_finsetSum I (fun i hi=>(hE i hi).1),?_⟩
  rw [integral_finsetSum I (fun i hi=>(hE i hi).1),Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi=>(hE i hi).2

end YauGap.Paper
