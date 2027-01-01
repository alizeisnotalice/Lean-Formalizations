module
public import Gap.Recovery.ActualPhaseP31CommonCostReadout
public import Gap.Geometry.CommonWeakTangential

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

theorem actual_P31_common_mass_budget (B:Transport.Range X c C T)
    {f:ℝ→ℝ}(hF:∀x,|f x|≤1)(W:ActualP31CommonJet B f):
    (∫⁻t,∫⁻x,ENNReal.ofReal (W.val t x)∂weighted ρ∂logTime T)≤
      ENNReal.ofReal (commonBandLength c C)*
        ENNReal.ofReal (∑ i∈X.indices,X.c i*∫x,componentFisherBase (X.component i) x∂weighted ρ):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let F x:=ENNReal.ofReal (X.weight x)
  have hM: (∫⁻t,∫⁻x,ENNReal.ofReal (W.val t x)∂τ∂logTime T)≤
      ∫⁻t,∫⁻x in centralBand c C s X.scale t,F x∂τ∂logTime T:=by
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    rw [←lintegral_indicator (band_measurable X B.hs.le c C t)]
    apply lintegral_mono_ae
    filter_upwards [W.val_eq t ht] with x hx
    by_cases h:x∈centralBand c C s X.scale t
    · rw [indicator_of_mem h]
      apply ENNReal.ofReal_le_ofReal
      rw [hx]
      refine mul_le_of_le_one_right ((X.weight_bounded B.hs.le).1 x) ?_
      simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (X.scale t x/s)) 2
    · simp [indicator_of_notMem h,(W.support t ht x h).1]
  have hFi := common_fisher_base_budget X B.hs
  have hWi:=commonWeight_integrable X B.hs.le
  have hR:=common_relative_strain X B.hs
  have hMLe:(∫x,X.weight x∂τ)≤∫x,commonFisherBase X x∂τ:=by
    have he: (∫x,commonFisherBase X x∂τ)=(∫x,X.weight x∂τ)+(∫x,commonRelativeStrain X x∂τ):=
      integral_add hWi hR.1
    rw [he]
    exact le_add_of_nonneg_right (integral_nonneg_of_ae hR.2.1)
  refine hM.trans ((common_fixed_band_time_lintegral B pair.2.2.1.2.1 hWi.aemeasurable.ennreal_ofReal).trans ?_)
  rw [←ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ (X.weight_bounded B.hs.le).1)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hMLe.trans hFi.2))
end YauGap.Recovery
