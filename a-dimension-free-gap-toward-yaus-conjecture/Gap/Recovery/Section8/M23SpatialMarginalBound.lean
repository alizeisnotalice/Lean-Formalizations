module
public import Gap.Recovery.Section8.M23TimeSpatialMarginal
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 1000000 in
theorem M23_spatial_marginal_bound {X:Type*}[MeasurableSpace X](σ:Measure X)[SFinite σ]
    (μ ν:Measure ℝ)[SFinite μ][SFinite ν]
    (q:ℝ→ℝ→X→ℝ)(hq:Measurable (fun e:(ℝ×ℝ)×X=>q e.1.1 e.1.2 e.2))
    (hI:∀ᵐx∂σ,Integrable (fun t=>∫β,q β t x∂ν) μ)
    (hF:∀ᵐx∂σ,∀ᵐt∂μ,Integrable (fun β=>q β t x) ν∧0≤ᵐ[ν](fun β=>q β t x))
    (f:X→ℝ)(k:ℝ)(hk:0≤k)
    (hP:∀ᵐx∂σ,f x≤k*(∫t,(∫β,q β t x∂ν)∂μ)):
    (∫⁻x,ENNReal.ofReal (f x)∂σ)≤
      ENNReal.ofReal k*(∫⁻t,∫⁻β,∫⁻x,ENNReal.ofReal (q β t x)∂σ∂ν∂μ):=by
  have hM:=M23_time_spatial_marginal σ μ ν q hq hI hF
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal k*ENNReal.ofReal (∫t,(∫β,q β t x∂ν)∂μ)∂σ :=by
      apply lintegral_mono_ae
      filter_upwards [hP] with x hx
      exact (ENNReal.ofReal_le_ofReal hx).trans_eq (ENNReal.ofReal_mul hk)
    _ = _ :=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hM]
end YauGap.Recovery
