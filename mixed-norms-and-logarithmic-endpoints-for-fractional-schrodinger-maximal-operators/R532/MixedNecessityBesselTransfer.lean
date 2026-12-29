module
public import R532.MixedNecessityMovingFinal
public import R532.ShortInteriorOperatorNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 5000000

theorem mixedNecessityWeight_zero (g:GlideSchwartz):shortWeightedInput 0 0 g=g:=by
  unfold shortWeightedInput
  have H:glidePaperSymbol 0 0 0 0=fun _=>1:=by
    funext x
    simp [glidePaperSymbol,actualLogWeight]
  rw [H]
  simp

theorem mixedNecessityWeight_add (s t:ℝ)(g:GlideSchwartz):
    shortWeightedInput s 0 (shortWeightedInput t 0 g)=shortWeightedInput (s+t) 0 g:=by
  unfold shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have H:glidePaperSymbol s 0 0 0 * glidePaperSymbol t 0 0 0=glidePaperSymbol (s+t) 0 0 0:=by
    funext η
    change glidePaperSymbol s 0 0 0 η*glidePaperSymbol t 0 0 0 η=_
    unfold glidePaperSymbol actualLogWeight
    simp only [Real.rpow_zero,mul_one]
    rw [←Complex.ofReal_mul,←Real.rpow_add (zero_lt_one.trans_le (actualJapanese_ge_one _))]
  rw [H]

theorem mixedNecessityBessel_bound {D:ℝ}(hD:0≤D){p:ℝ≥0∞}(hp:2≤p):
    ∃C>0,∀g:GlideSchwartz,eLpNorm (shortWeightedInput (-D) 0 g) p volume≤ENNReal.ofReal C*eLpNorm g p volume:=by
  by_cases h:D=0
  · refine ⟨1,by norm_num,?_⟩
    intro g
    simp [h,mixedNecessityWeight_zero]
  have hD0:0<D:=lt_of_le_of_ne hD (Ne.symm h)
  let m:=shortInteriorBessel D
  let A:=4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)
  let C:=A+1
  have hI:=shortInteriorBessel_density_integrable hD0
  have hL:=shortInteriorBessel_limits hD0
  have hm:ContDiffOn ℝ 2 m (Ioi 0):=((shortInteriorBessel_smooth D).of_le (by simp)).contDiffOn
  have hA:0≤A:=by unfold A;positivity [shortInteriorKernelMass_nonneg,integral_nonneg (μ:=volume.restrict (Ioi 0)) (fun u:ℝ=>abs_nonneg (shortInteriorTriangleDensity m u))]
  have hC:0<C:=by unfold C;linarith
  refine ⟨C,hC,?_⟩
  intro g
  have hAC:ENNReal.ofReal A≤ENNReal.ofReal C:=ENNReal.ofReal_le_ofReal (by unfold C;linarith)
  by_cases htop:p=⊤
  · rw [htop,eLpNorm_exponent_top (shortWeightedInput (-D) 0 g).continuous.aestronglyMeasurable,eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    apply ae_of_all
    intro x
    have H:=shortInteriorMultiplier_split m 0 hm hI hL.1 hL.2 g x
    rw [Complex.ofReal_zero,zero_mul,zero_add] at H
    rw [←ofReal_norm,shortInteriorBessel_physical D g,H]
    refine (shortInteriorTriangleMix_dominated m hI g x).trans ?_
    unfold shortInteriorConvolution
    let K:=shortInteriorTriangleEnvelope m
    have hK:Measurable K:=shortInteriorTriangleEnvelope_measurable m
    calc
      _≤∫⁻y,K (x-y)*eLpNormEssSup g volume:=by
        apply lintegral_mono_ae
        filter_upwards [ae_le_eLpNormEssSup (f:=g) (μ:=volume)] with y hy
        exact mul_le_mul_right hy _
      _= (∫⁻y,K y)*eLpNormEssSup g volume:=by
        have hKm:Measurable (fun y:ℝ=>K (x-y)):=hK.comp (by fun_prop)
        rw [lintegral_mul_const _ hKm,((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hK]
      _≤_:=mul_le_mul_left ((shortInteriorTriangleEnvelope_mass m hI).trans hAC) _
  · have hP:1<p.toReal:=by
      have H:=ENNReal.toReal_mono htop hp
      norm_num at H
      linarith
    have hP0:0<p.toReal:=by linarith
    have he:p=ENNReal.ofReal p.toReal:=(ENNReal.ofReal_toReal htop).symm
    rw [he,←shortInteriorLpNorm_eq_eLpNorm hP0,←shortInteriorLpNorm_eq_eLpNorm hP0,shortInteriorBessel_physical]
    have H:=shortInteriorMultiplier_bound m 0 hm hI hL.1 hL.2 hP g
    rw [abs_zero,zero_add] at H
    exact H.trans (mul_le_mul_left hAC _)

end
end R532
