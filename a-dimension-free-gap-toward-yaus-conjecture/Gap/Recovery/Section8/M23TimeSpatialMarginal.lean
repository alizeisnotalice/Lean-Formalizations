module
public import Gap.Recovery.Section8.ActualM23GeneralWedgeFields
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
theorem M23_time_spatial_marginal {X:Type*}[MeasurableSpace X](σ:Measure X)[SFinite σ]
    (μ ν:Measure ℝ)[SFinite μ][SFinite ν]
    (q:ℝ→ℝ→X→ℝ)(hq:Measurable (fun e:(ℝ×ℝ)×X=>q e.1.1 e.1.2 e.2))
    (hI:∀ᵐx∂σ,Integrable (fun t=>∫β,q β t x∂ν) μ)
    (hF:∀ᵐx∂σ,∀ᵐt∂μ,Integrable (fun β=>q β t x) ν∧0≤ᵐ[ν](fun β=>q β t x)):
    (∫⁻x,ENNReal.ofReal (∫t,(∫β,q β t x∂ν)∂μ)∂σ)=
      ∫⁻t,∫⁻β,∫⁻x,ENNReal.ofReal (q β t x)∂σ∂ν∂μ:=by
  let F(t:ℝ)(x:X):=∫⁻β,ENNReal.ofReal (q β t x)∂ν
  have hFm:Measurable (Function.uncurry F):=by
    let E(z:(ℝ×X)×ℝ):=( (z.2,z.1.1),z.1.2 )
    have hE:Measurable E:=(measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd
    exact (hq.comp hE).ennreal_ofReal.lintegral_prod_right'
  have h1:(∫⁻x,ENNReal.ofReal (∫t,(∫β,q β t x∂ν)∂μ)∂σ)=∫⁻x,∫⁻t,F t x∂μ∂σ:=by
    apply lintegral_congr_ae
    filter_upwards [hI,hF] with x hx hf
    have hq₀:0≤ᵐ[μ]fun t=>∫β,q β t x∂ν:=hf.mono fun _ h=>integral_nonneg_of_ae h.2
    rw [ofReal_integral_eq_lintegral_ofReal hx hq₀]
    apply lintegral_congr_ae
    filter_upwards [hf] with t ht
    exact ofReal_integral_eq_lintegral_ofReal ht.1 ht.2
  rw [h1,←lintegral_lintegral_swap hFm.aemeasurable]
  apply lintegral_congr
  intro t
  have harg:Measurable (fun z:ℝ×X=>((z.1,t),z.2)):=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact (lintegral_lintegral_swap ((hq.comp harg).ennreal_ofReal).aemeasurable).symm
end YauGap.Recovery
