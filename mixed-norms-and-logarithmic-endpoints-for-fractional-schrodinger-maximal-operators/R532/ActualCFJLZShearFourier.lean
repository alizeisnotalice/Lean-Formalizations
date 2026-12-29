module
public import R532.ActualCFJLZStageRecursion
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

theorem plane_inner (x y:Plane):inner ℝ x y=x 0*y 0+x 1*y 1:=by
  simp [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,mul_comm]

def shearDual (v p q:ℝ)(ξ:Plane):Plane:=
  planePair (p*ξ 0) (q*(ξ 1-v*ξ 0))

theorem upperShear_inner_dual (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(x ξ:Plane):
    inner ℝ (upperShear v p q hp hq x) (shearDual v p q ξ)=inner ℝ x ξ:=by
  simp [plane_inner,shearDual]
  field_simp
  ring

theorem forward_upperShear (ψ:Packet)(v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0)(ξ:Plane):
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (upperShear v p q hp hq) ψ) ξ=
      (planeFactor (upperShear v p q hp hq):ℝ) • 𝓕 ψ (shearDual v p q ξ):=by
  let A:=upperShear v p q hp hq
  rw [packet_forward_integral,packet_forward_integral]
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply]
  rw [←plane_integral_comp A (fun x=>planePhase (-x) (shearDual v p q ξ)*ψ x)]
  apply integral_congr_ae
  filter_upwards [] with x
  change planePhase (-x) ξ*ψ (A x)=planePhase (-(A x)) (shearDual v p q ξ)*ψ (A x)
  congr 1
  unfold planePhase
  simp only [inner_neg_left]
  rw [upperShear_inner_dual]

/-- Exact determinant of the actual upper physical shear. -/
theorem upperShear_det (v p q:ℝ)(hp:p ≠ 0)(hq:q ≠ 0):
    LinearMap.det (upperShear v p q hp hq).toLinearEquiv.toLinearMap=1/(p*q):=by
  let e:= (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [←LinearMap.det_toMatrix e,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,e,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,
    PiLp.single_apply]
  ring

theorem planeFactor_det (A:Plane≃L[ℝ]Plane):
    (planeFactor A:ℝ)=|(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|:=by
  have hd:LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0:=by
    rw [←LinearEquiv.coe_det]; exact Units.ne_zero _
  have hmap:=Measure.map_linearMap_addHaar_eq_smul_addHaar (volume:Measure Plane) hd
  change Measure.map A volume=ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume at hmap
  rw [planeFactor_map] at hmap
  let B:=Metric.ball (0:Plane) 1
  have hB0:volume B ≠ 0:=(Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hBt:volume B ≠ ∞:=measure_ball_lt_top.ne
  have e:=congrArg (fun μ:Measure Plane=>μ B) hmap
  simp only [Measure.smul_apply,NNReal.smul_def] at e
  have ee:((planeFactor A:ℝ≥0∞)*volume B)=ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| * volume B:=e
  have ee':(planeFactor A:ℝ≥0∞)=ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|:=by
    have hh:=congrArg (fun z:ℝ≥0∞=>z*(volume B)⁻¹) ee
    simpa only [mul_assoc,ENNReal.mul_inv_cancel hB0 hBt,mul_one] using hh
  have hh:=congrArg ENNReal.toReal ee'
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using hh

theorem upperShear_planeFactor (v p q:ℝ)(hp:0 < p)(hq:0 < q):
    (planeFactor (upperShear v p q hp.ne' hq.ne'):ℝ)=p*q:=by
  rw [planeFactor_det,upperShear_det,one_div,inv_inv,abs_of_pos (mul_pos hp hq)]

/-- The precise normalized unit-integral χ convolution kernel, with the
literal A⁻³ density factor. -/
def tubeKernel (ψ:Packet)(v A:ℝ)(hA:0 < A):Packet:=
  (↑(A^3)⁻¹:ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne')) ψ

@[simp] theorem tubeKernel_apply (ψ:Packet)(v A:ℝ)(hA:0 < A)(x:Plane):
    tubeKernel ψ v A hA x=(↑(A^3)⁻¹:ℂ)*ψ (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne') x):=by
  simp [tubeKernel]

theorem tubeKernel_integral (ψ:Packet)(v A:ℝ)(hA:0 < A):
    (∫x,tubeKernel ψ v A hA x)=∫x,ψ x:=by
  simp only [tubeKernel_apply]
  rw [integral_const_mul,plane_integral_comp,upperShear_planeFactor v A (A^2) hA (pow_pos hA _)]
  simp [Complex.real_smul]
  field_simp [hA.ne']

def shearCap (v p q R:ℝ):Set Plane:=
  {ξ | |ξ 0| ≤ R/p ∧ |ξ 1-v*ξ 0| ≤ R/q}

def freqBox (R:ℝ):Set Plane:={ξ | |ξ 0| ≤ R ∧ |ξ 1| ≤ R}

theorem upperShear_forwardSupport {ψ:Packet}{R:ℝ}(hf:ForwardSupport ψ (freqBox R))
    (v p q:ℝ)(hp:0 < p)(hq:0 < q):
    ForwardSupport (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (upperShear v p q hp.ne' hq.ne') ψ)
      (shearCap v p q R):=by
  intro ξ hξ
  have hn:𝓕 ψ (shearDual v p q ξ) ≠ 0:=by
    intro h
    apply hξ
    change 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (upperShear v p q hp.ne' hq.ne') ψ) ξ=0
    rw [forward_upperShear,h,smul_zero]
  have hh:=hf hn
  simp only [freqBox,mem_setOf_eq,shearDual,planePair_zero,planePair_one,abs_mul,abs_of_pos hp,abs_of_pos hq] at hh
  exact ⟨(le_div_iff₀ hp).2 (by linarith), (le_div_iff₀ hq).2 (by linarith)⟩

theorem tubeKernel_forwardSupport {ψ:Packet}{R:ℝ}(hf:ForwardSupport ψ (freqBox R))
    (v A:ℝ)(hA:0 < A):
    ForwardSupport (tubeKernel ψ v A hA) (shearCap v A (A^2) R):=by
  intro ξ hξ
  apply upperShear_forwardSupport hf v A (A^2) hA (pow_pos hA _) 
  intro h
  apply hξ
  change 𝓕 (tubeKernel ψ v A hA) ξ=0
  rw [tubeKernel,FourierTransform.fourier_smul,SchwartzMap.smul_apply]
  change 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (upperShear v A (A^2) hA.ne' (pow_ne_zero _ hA.ne')) ψ) ξ=0 at h
  rw [h,smul_zero]

theorem localizationKernel_forwardSupport {ψ:Packet}{R:ℝ}(hf:ForwardSupport ψ (freqBox R))
    (v A L:ℝ)(hA:0 < A)(hL:0 < L):
    ForwardSupport (localizationKernel ψ v A L hA hL) (shearCap v (A*L^2) (A^2*L^2) R):=
  upperShear_forwardSupport hf v _ _ (by positivity) (by positivity)

end
end R532.Decoupling
