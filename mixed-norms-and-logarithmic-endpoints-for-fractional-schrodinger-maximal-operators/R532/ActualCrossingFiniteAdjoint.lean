module
public import R532.ActualCrossingFiniteKernel

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 3000000

namespace ActualCrossingFiniteKernel

theorem integral_restrict_eq (S:Set ℝ)(hS:MeasurableSet S)(g:ℝ→ℂ)(hOff:∀x∉S,g x=0):
    (∫x in S,g x)=∫x:ℝ,g x:=by
  rw [←integral_indicator hS]
  congr 1
  funext x
  by_cases hx:x∈S
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,hOff x hx]

theorem forward_restrict (D:ActualCrossingFiniteKernel)(f:ActualL2)(x:ℝ):
    D.forward f x=annularFiniteForward (volume.restrict D.F) D.k f x:=by
  rw [D.forward_integral,annularFiniteForward]
  exact (integral_restrict_eq D.F D.hF _ (fun ξ hξ=>by rw [D.offF ξ hξ x,zero_mul])).symm

def adjointField (D:ActualCrossingFiniteKernel)(S:Set ℝ)(h:ℝ→ℂ):ℝ→ℂ:=
  actualFiniteAdjoint (volume.restrict S) D.k h

theorem adjointField_memLp (D:ActualCrossingFiniteKernel)(S:Set ℝ)(hS:MeasurableSet S)(hV:volume S≠⊤)
    (h:ℝ→ℂ)(hh:ActualSupportedTest S h):MemLp (D.adjointField S h) 2 volume:=by
  let μ:=volume.restrict S
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  apply memLp_supported D.F D.hF D.hFV _ (actualFiniteAdjoint_measurable μ D.k h D.hk hh.1)
    (B:=D.B*volume.real S) (mul_nonneg D.hB measureReal_nonneg)
  · intro ξ
    unfold actualFiniteAdjoint
    have H:=norm_integral_le_of_norm_le_const (μ:=μ) (C:=D.B) (f:=fun x=>conj (D.k x ξ)*h x) (ae_of_all _ fun x=>by
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul (D.bounded x ξ) (hh.2.1 x) (norm_nonneg _) D.hB).trans_eq (mul_one _))
    simpa [μ,measureReal_restrict_apply MeasurableSet.univ] using H
  · intro ξ hξ
    unfold actualFiniteAdjoint
    simp [D.offF ξ hξ]

theorem adjointField_integral (D:ActualCrossingFiniteKernel)(S:Set ℝ)(hS:MeasurableSet S)(hV:volume S≠⊤)
    (h:ℝ→ℂ)(hh:ActualSupportedTest S h)(f:ActualL2):
    (∫ξ:ℝ,conj (D.adjointField S h ξ)*f ξ)=(∫x:ℝ,conj (h x)*D.forward f x):=by
  let μ:=volume.restrict S
  let ν:=volume.restrict D.F
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  haveI:IsFiniteMeasure ν:=⟨by simpa [ν] using D.hFV.lt_top⟩
  have hf:MemLp (f:ℝ→ℂ) 2 ν:=(Lp.memLp f).restrict _
  have H:=annularForward_pair μ ν D.k (f:ℝ→ℂ) h D.hk (Lp.stronglyMeasurable f).measurable
    (hf.integrable (by norm_num)) hh.1 D.B 1 D.hB (by norm_num) D.bounded hh.2.1
  change (∫x in S,conj (h x)*annularFiniteForward (volume.restrict D.F) D.k f x)=(∫ξ in D.F,conj (D.adjointField S h ξ)*f ξ) at H
  simp_rw [←D.forward_restrict f] at H
  change (∫x in S,conj (h x)*D.forward f x)=(∫ξ in D.F,conj (D.adjointField S h ξ)*f ξ) at H
  rw [integral_restrict_eq S hS _ (fun x hx=>by rw [hh.2.2 x hx,map_zero,zero_mul]),
    integral_restrict_eq D.F D.hF _ (fun ξ hξ=>by simp [adjointField,actualFiniteAdjoint,D.offF ξ hξ])] at H
  exact H.symm

theorem frequencyOperator_adjoint_eq (D:ActualCrossingFiniteKernel)(S:Set ℝ)(hS:MeasurableSet S)
    (hV:volume S≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest S h):
    D.frequencyOperator.adjoint ((actualSupportedTest_memLp hh hS hV).toLp h)=
      (D.adjointField_memLp S hS hV h hh).toLp (D.adjointField S h):=by
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  calc
    _=(∫x:ℝ,conj (h x)*D.forward f x):=by
      apply integral_congr_ae
      filter_upwards [(actualSupportedTest_memLp hh hS hV).coeFn_toLp,D.frequencyOperator_ae f] with x h1 h2
      rw [h1,h2]
      exact RCLike.inner_apply' _ _
    _=(∫ξ:ℝ,conj (D.adjointField S h ξ)*f ξ):=(D.adjointField_integral S hS hV h hh f).symm
    _=_:=by
      apply integral_congr_ae
      filter_upwards [(D.adjointField_memLp S hS hV h hh).coeFn_toLp] with ξ hξ
      rw [hξ]
      exact (RCLike.inner_apply' _ _).symm

theorem physicalOperator_adjoint_eq (D:ActualCrossingFiniteKernel)(S:Set ℝ)(hS:MeasurableSet S)
    (hV:volume S≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest S h):
    D.physicalOperator.adjoint ((actualSupportedTest_memLp hh hS hV).toLp h)=
      𝓕⁻ ((D.adjointField_memLp S hS hV h hh).toLp (D.adjointField S h):ActualL2):=by
  apply ext_inner_right ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left,←Lp.inner_fourier_eq (𝓕⁻ _) f,FourierTransform.fourier_fourierInv_eq]
  rw [←D.frequencyOperator_adjoint_eq S hS hV h hh,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem physicalOperator_adjoint_quadratic (D:ActualCrossingFiniteKernel)(S:Set ℝ)(hS:MeasurableSet S)
    (hV:volume S≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest S h):
    (⟪D.physicalOperator.adjoint ((actualSupportedTest_memLp hh hS hV).toLp h),
      D.physicalOperator.adjoint ((actualSupportedTest_memLp hh hS hV).toLp h)⟫_ℂ).re=
      ∫x in S,∫y in S,actualTTstarPair (actualFiniteGramKernel (volume.restrict D.F) D.k) h x y:=by
  let μ:=volume.restrict S
  let ν:=volume.restrict D.F
  haveI:IsFiniteMeasure μ:=⟨by simpa [μ] using hV.lt_top⟩
  haveI:IsFiniteMeasure ν:=⟨by simpa [ν] using D.hFV.lt_top⟩
  let g:=D.adjointField S h
  have hg:=D.adjointField_memLp S hS hV h hh
  rw [D.physicalOperator_adjoint_eq S hS hV h hh,←Lp.inner_fourier_eq,FourierTransform.fourier_fourierInv_eq]
  rw [←actualL2_integral_inner]
  have H:=actualFiniteGram_identity μ ν D.k h D.hk hh.1 D.hB (by norm_num : (0:ℝ)≤1) D.bounded hh.2.1
  change (∫ξ in D.F,‖g ξ‖^2)=_ at H
  have hEq:(∫ξ in D.F,‖g ξ‖^2)=(∫ξ:ℝ,‖g ξ‖^2):=by
    rw [←integral_indicator D.hF]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by by_cases hξ:ξ∈D.F <;> simp [hξ,g,adjointField,actualFiniteAdjoint,D.offF]
  rw [hEq] at H
  refine (integral_congr_ae ?_).trans H
  filter_upwards [hg.coeFn_toLp] with ξ hξ
  rw [hξ]

end ActualCrossingFiniteKernel
end
end R532
