module
public import R532.ActualAnnularCutoffKernel

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate InnerProductSpace
noncomputable section

def annularKernelL1:ℝ≥0∞:=∫⁻x,‖𝓕⁻ localFrequencyCutoff x‖ₑ

theorem annularKernelL1_ne_top:annularKernelL1≠⊤:=by
  have hI:Integrable (𝓕⁻ localFrequencyCutoff):=by
    rw[show localFrequencyCutoff=lineCutoff 0 1 by funext x;simp[lineCutoff]]
    exact lineCutoff_inverse_integrable (by norm_num)
  rw[annularKernelL1,←ofReal_integral_norm_eq_lintegral_eNorm hI]
  exact ENNReal.ofReal_ne_top

theorem lineCutoff_inverse_EL1 {a r:ℝ}(hr:0<r): (∫⁻x,‖𝓕⁻ (lineCutoff a r) x‖ₑ)=annularKernelL1:=by
  have hI:Integrable (𝓕⁻ localFrequencyCutoff):=by
    rw[show localFrequencyCutoff=lineCutoff 0 1 by funext x;simp[lineCutoff]]
    exact lineCutoff_inverse_integrable (by norm_num)
  rw[annularKernelL1,←ofReal_integral_norm_eq_lintegral_eNorm (lineCutoff_inverse_integrable hr),
    ←ofReal_integral_norm_eq_lintegral_eNorm hI,lineCutoff_inverse_L1 hr]

def lineCutoffFrequency (a r:ℝ)(f:LineL2):ℝ→ℂ:=fun ξ=>lineCutoff a r ξ*(𝓕 f:LineL2) ξ

theorem lineCutoffFrequency_mem (a r:ℝ)(f:LineL2):MemLp (lineCutoffFrequency a r f) 2:=by
  apply (Lp.memLp (𝓕 f:LineL2)).norm.mono'
  · unfold lineCutoffFrequency
    exact ((lineCutoff_smooth a r).continuous.measurable.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  · exact ae_of_all _ fun ξ=>by
      rw[lineCutoffFrequency,norm_mul]
      simpa using mul_le_of_le_one_left (norm_nonneg ((𝓕 f:LineL2) ξ)) (lineCutoff_norm a r ξ)

theorem lineCutoffFrequency_integrable {a r:ℝ}(hr:0<r)(f:LineL2):Integrable (lineCutoffFrequency a r f):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (a-r) (a+r)) ?_).mp
    (((lineCutoffFrequency_mem a r f).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  intro x hx
  apply lineCutoff_support hr
  intro hz
  exact hx (by simp [lineCutoffFrequency,hz])

def lineSmoothOperator (a r:ℝ)(f:LineL2):ℝ→ℂ:=𝓕⁻ (lineCutoffFrequency a r f)

theorem lineSmoothOperator_measurable {a r:ℝ}(hr:0<r)(f:LineL2):Measurable (lineSmoothOperator a r f):=by
  let hI:=lineCutoffFrequency_integrable (a:=a) hr f
  rw[lineSmoothOperator,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)]
  exact (BoundedContinuousFunction.continuous _).measurable

theorem lineSmoothOperator_power {a r p:ℝ}(hr:0<r)(hp:1<p)(f:LineL2):
    (∫⁻x,‖lineSmoothOperator a r f x‖ₑ^p)≤annularKernelL1^p*(∫⁻x,‖f x‖ₑ^p):=by
  have hK:Measurable (𝓕⁻ (lineCutoff a r)):=by
    let q:LinePacket:=(lineCutoff_compact (a:=a) hr).toSchwartzMap (lineCutoff_smooth a r)
    change Measurable (𝓕⁻ (q:ℝ→ℂ))
    rw[SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ q).continuous.measurable
  have H:=lineConvolution_young _ (f:ℝ→ℂ) hK (Lp.stronglyMeasurable f).measurable hp
  simp only [lineCutoff_inverse_EL1 hr] at H
  have he:∀x,lineSmoothOperator a r f x=∫y,𝓕⁻ (lineCutoff a r) (x-y)*f y:=
    lineSmooth_convolution _ (lineCutoff_compact hr) (lineCutoff_smooth a r) f
  simpa only [he] using H

def lineSharpFrequency (a r:ℝ)(f:LineL2):ℝ→ℂ:=(Ioc (a-r/2) (a+r/2)).indicator (𝓕 f:LineL2)

theorem lineSharpFrequency_mem (a r:ℝ)(f:LineL2):MemLp (lineSharpFrequency a r f) 2:=
  (Lp.memLp (𝓕 f:LineL2)).indicator measurableSet_Ioc.nullMeasurableSet

theorem lineSharpFrequency_integrable (a r:ℝ)(f:LineL2):Integrable (lineSharpFrequency a r f):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (a-r/2) (a+r/2)) ?_).mp
    (((lineSharpFrequency_mem a r f).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  intro x hx
  have h:x∈Ioc (a-r/2) (a+r/2):=by
    by_contra H
    exact hx (indicator_of_notMem H _)
  exact Ioc_subset_Icc_self h

def lineSharpOperator (a r:ℝ)(f:LineL2):ℝ→ℂ:=𝓕⁻ (lineSharpFrequency a r f)

theorem lineSharpOperator_measurable (a r:ℝ)(f:LineL2):Measurable (lineSharpOperator a r f):=by
  let hI:=lineSharpFrequency_integrable a r f
  rw[lineSharpOperator,←Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hI)]
  exact (BoundedContinuousFunction.continuous _).measurable

theorem lineSharpFrequency_eq {a r:ℝ}(hr:0<r)(f:LineL2):
    lineSharpFrequency a r f=(Ioc (a-r/2) (a+r/2)).indicator (lineCutoffFrequency a r f):=by
  funext x
  by_cases h:x∈Ioc (a-r/2) (a+r/2)
  · simp [lineSharpFrequency,lineCutoffFrequency,h,lineCutoff_one hr (Ioc_subset_Icc_self h)]
  · simp [lineSharpFrequency,h]

end
end R532.CFJLZSelection
