module
public import R532.ActualDiagonalLPVariable
public import R532.ActualAnnularPhysicalInput
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators
noncomputable section

def diagonalSmoothProjection (χ:ℝ→ℂ)(f:LineL2):ℝ→ℂ:=𝓕⁻ (physicalFrequencyCutoff f χ)

theorem diagonalSmoothProjection_frequency_integrable (χ:ℝ→ℂ)(hm:Measurable χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(f:LineL2):
    Integrable (physicalFrequencyCutoff f χ):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport χ) ?_).mp
    (((physicalFrequencyCutoff_mem f χ hm D hD hB).locallyIntegrable (by norm_num)).integrableOn_isCompact hc)
  intro x hx
  apply subset_closure
  by_contra h
  exact hx (by simp[physicalFrequencyCutoff,show χ x=0 by simpa [Function.mem_support] using h])

theorem diagonalSmoothProjection_measurable (χ:ℝ→ℂ)(hm:Measurable χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(f:LineL2):
    Measurable (diagonalSmoothProjection χ f):=by
  rw[diagonalSmoothProjection,←Real.Lp.fourierTransformInv_toLp
    (memLp_one_iff_integrable.mpr (diagonalSmoothProjection_frequency_integrable χ hm hc D hD hB f))]
  exact (BoundedContinuousFunction.continuous _).measurable

theorem diagonalSmoothProjection_add (χ:ℝ→ℂ)(hm:Measurable χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(f g:LineL2)(x:ℝ):
    diagonalSmoothProjection χ (f+g) x=diagonalSmoothProjection χ f x+diagonalSmoothProjection χ g x:=by
  have he:physicalFrequencyCutoff (f+g) χ=ᵐ[volume](physicalFrequencyCutoff f χ+physicalFrequencyCutoff g χ):=by
    unfold physicalFrequencyCutoff
    rw[fourier_add f g]
    filter_upwards [Lp.coeFn_add (𝓕 f:LineL2) (𝓕 g:LineL2)] with ξ hξ
    rw[hξ,Pi.add_apply,mul_add]
    rfl
  unfold diagonalSmoothProjection
  rw[Real.fourierInv_congr_ae he x]
  simp only[lineFourierInv_function,Pi.add_apply,mul_add]
  have H (v:LineL2):Integrable (fun ξ=>linePhase ξ x*physicalFrequencyCutoff v χ ξ):=by
    apply (diagonalSmoothProjection_frequency_integrable χ hm hc D hD hB v).mono
    · have hm':Measurable (fun ξ=>linePhase ξ x):=by unfold linePhase;fun_prop
      exact hm'.aestronglyMeasurable.mul (diagonalSmoothProjection_frequency_integrable χ hm hc D hD hB v).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by simp
  rw[integral_add (H f) (H g)]

theorem diagonalSmoothProjection_two (χ:ℝ→ℂ)(hm:Measurable χ)(hc:HasCompactSupport χ)
    (D:ℝ)(hD:0≤D)(hB:∀ξ,‖χ ξ‖≤D)(f:LineL2):
    (∫⁻x,‖diagonalSmoothProjection χ f x‖ₑ^(2:ℝ))=
      ∫⁻ξ,‖χ ξ‖ₑ^(2:ℝ)*‖(𝓕 f:LineL2) ξ‖ₑ^(2:ℝ):=by
  let h:LineL2:=(physicalFrequencyCutoff_mem f χ hm D hD hB).toLp _
  have hAE:(𝓕⁻ h:LineL2)=ᵐ[volume]diagonalSmoothProjection χ f:=
    lineInv_toLp _ (diagonalSmoothProjection_frequency_integrable χ hm hc D hD hB f)
  have he: (∫⁻x,‖diagonalSmoothProjection χ f x‖ₑ^(2:ℝ))=(∫⁻x,‖(𝓕⁻ h:LineL2) x‖ₑ^(2:ℝ)):=by
    apply lintegral_congr_ae
    filter_upwards [hAE] with x hx
    rw[hx]
  rw[he,←lineFourier_two_energy (𝓕⁻ h:LineL2),fourier_fourierInv_eq]
  apply lintegral_congr_ae
  filter_upwards [(physicalFrequencyCutoff_mem f χ hm D hD hB).coeFn_toLp] with x hx
  change h x=_ at hx
  rw[hx,physicalFrequencyCutoff,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

theorem diagonalSmoothProjection_Linf (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (f:LineL2)(C L:ℝ)(hC:0≤C)(_hL:0≤L)(hK:(∫x,‖𝓕⁻ χ x‖)≤L)
    (hf:∀ᵐ y∂volume,‖f y‖≤C)(x:ℝ):
    ‖diagonalSmoothProjection χ f x‖≤L*C:=by
  have he:diagonalSmoothProjection χ f x=∫y,𝓕⁻ χ (x-y)*f y:=lineSmooth_convolution χ hc hs f x
  let K:=𝓕⁻ χ
  let q:LinePacket:=hc.toSchwartzMap hs
  have hI:Integrable K:=by
    change Integrable (𝓕⁻ (q:ℝ→ℂ))
    rw[SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).integrable
  have hm:MeasurePreserving (fun y:ℝ=>x-y) volume volume:=volume.measurePreserving_sub_left x
  have hk:Integrable (fun y=>K (x-y)):=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hI).comp_measurePreserving hm)
  have hprod:Integrable (fun y=>K (x-y)*f y):=by
    apply (hk.norm.const_mul C).mono
    · exact hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    · filter_upwards [hf] with y hy
      rw[norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw[he]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _≤∫y,‖K (x-y)‖*C:=integral_mono_ae hprod.norm (hk.norm.mul_const C) (by
      filter_upwards[hf] with y hy
      rw[norm_mul];exact mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    _=(∫y,‖K (x-y)‖)*C:=integral_mul_const _ _
    _≤L*C:=by
      rw[hm.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y=>‖K y‖)]
      exact mul_le_mul_of_nonneg_right hK hC
end
end R532
