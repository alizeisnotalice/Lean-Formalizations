module
public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Recovery.WeakPositiveTraceTensors
public import Gap.Moving.KernelSpatialTransport

@[expose] public noncomputable section
namespace YauGap.Paper
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Recovery
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ V:Amb n→ℝ}{A:Amb n→End n}{s l q:ℝ}

theorem integrable_densityTimes_iff (pair:SmoothPair ρ A) {F:Amb n→ℝ}:
    Integrable (ρ*F) (round n) ↔ Integrable F (weighted ρ):=by
  constructor
  · intro hi
    have hm:=ENNReal.measurable_ofReal.comp pair.1.continuous.measurable
    apply (integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).mpr
    apply hi.congr
    filter_upwards [round_support n] with x hx
    change ρ x*F x=(ENNReal.ofReal (ρ x)).toReal*F x
    rw [ENNReal.toReal_ofReal (pair.2.2.2 x hx).1.le]
  · exact integrable_densityTimes pair

/-- Literal weighted-law M37 for arbitrary nonnegative integrable V and
a true weak scalar H¹ jet; the source bound is s times the heat parameter. -/
theorem lemma_9_3_weak_scalar (hn:0<n)(p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    (hs:0<s)(hl:0<l)(hq:0≤q)
    (hV:Integrable V (weighted ρ))(hV0:0≤ᵐ[weighted ρ] V)
    (hHeat:∀ᵐx∂round n,positiveHeatPrimitive n l (ρ*V) x≤ENNReal.ofReal (s*q))
    {Y:Amb n→ℝ}{dY:Amb n→Amb n}(hY:VolumeHOne Y dY):
    Integrable (fun x=>V x*(Y x)^2) (weighted ρ) ∧
      (∫x,V x*(Y x)^2∂weighted ρ)≤s*q/(1-Real.exp (-1))*
        (∫x,l⁻¹*(Y x)^2+‖dY x‖^2∂round n):=by
  have hF:Integrable (ρ*V) (round n):=integrable_densityTimes pair hV
  have hF0:0≤ᵐ[round n] (ρ*V):=by
    filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hV0] with x hx h
    exact mul_nonneg (pair.2.2.2 x hx).1.le h
  obtain ⟨hi,hB⟩:=round_weak_single_time_trace hn hF hF0 hY hl (mul_nonneg hs.le hq) hHeat
  rw [weighted_integral_eq_mul pair]
  have he:(fun x=>ρ x*(V x*(Y x)^2))=fun x=>(ρ*V) x*(Y x)^2:=by funext x;change ρ x*(V x*(Y x)^2)=ρ x*V x*(Y x)^2;ring
  rw [he]
  refine ⟨(integrable_densityTimes_iff pair).mp ?_,hB⟩
  change Integrable (fun x=>ρ x*(V x*(Y x)^2)) (round n)
  rwa [he]
end YauGap.Paper
