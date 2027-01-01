module
public import Gap.Recovery.Section8.M23WeightedNormSplit
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry
open scoped ENNReal
variable {X E H:Type*}[MeasurableSpace X][NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][NormedAddCommGroup H][MeasurableSpace H][BorelSpace H]
  {τ μ:Measure X}[SFinite τ][SFinite μ]{ν:Measure ℝ}
set_option maxHeartbeats 1000000 in
theorem m23_before_marker_split_costs {F:ℝ→X→ℝ}{Z:ℝ→X→H}{W U V:ℝ→X→E}
    (hF:Measurable (Function.uncurry F))(hZ:Measurable (Function.uncurry Z))(hU:Measurable (Function.uncurry U))
    (hSplit:∀ᵐt∂ν,W t=ᵐ[μ]U t+V t)
    (hAC:τ≪μ):
    (∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖W t x‖^2)∂τ∂ν)≤
      2*((∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖U t x‖^2)∂τ∂ν)+(∫⁻t,∫⁻x,ENNReal.ofReal ((F t x)^2*‖V t x‖^2)∂τ∂ν)) ∧
    (∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖W t x‖^2)∂μ∂ν)≤
      2*((∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖U t x‖^2)∂μ∂ν)+(∫⁻t,∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖V t x‖^2)∂μ∂ν)):=by
  have hFm:Measurable (fun t=>∫⁻x,ENNReal.ofReal ((F t x)^2*‖U t x‖^2)∂τ):=((hF.pow_const 2).mul (hU.norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  have hZm:Measurable (fun t=>∫⁻x,ENNReal.ofReal (‖Z t x‖^2*‖U t x‖^2)∂μ):=((hZ.norm.pow_const 2).mul (hU.norm.pow_const 2)).ennreal_ofReal.lintegral_prod_right'
  constructor
  · rw [←lintegral_add_left hFm,←lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [hSplit] with t ht
    exact m23_weighted_norm_split (ae_of_all _ fun x=>sq_nonneg _) (((Measurable.of_uncurry_left hF).pow_const 2).mul ((Measurable.of_uncurry_left hU).norm.pow_const 2)).ennreal_ofReal (hAC.ae_le ht)
  · rw [←lintegral_add_left hZm,←lintegral_const_mul' _ _ (by norm_num:(2:ℝ≥0∞)≠⊤)]
    apply lintegral_mono_ae
    filter_upwards [hSplit] with t ht
    exact m23_weighted_norm_split (ae_of_all _ fun x=>sq_nonneg _) (((Measurable.of_uncurry_left hZ).norm.pow_const 2).mul ((Measurable.of_uncurry_left hU).norm.pow_const 2)).ennreal_ofReal ht
end YauGap.Recovery
