module
public import R532.ShortInteriorConvolution
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorRect (u:ℝ)(η:ℝ):ℂ:=(Icc (-u/2) (u/2)).indicator (fun _:ℝ=>(1:ℂ)) η

def shortInteriorTriangle (u:ℝ)(η:ℝ):ℂ:=(max 0 (1-|η|/u):ℝ)

theorem shortInteriorRect_integrable (u:ℝ):Integrable (shortInteriorRect u):=by
  unfold shortInteriorRect
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by finiteness)

theorem shortInteriorRect_memLp (u:ℝ):MemLp (shortInteriorRect u) 2:=by
  unfold shortInteriorRect
  exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1:ℂ) (Or.inr (by finiteness))

theorem shortInteriorRect_conv {u:ℝ}(hu:0<u)(η:ℝ):
    (shortInteriorRect u ⋆[ContinuousLinearMap.mul ℂ ℂ] shortInteriorRect u) η=
      (u:ℂ)*shortInteriorTriangle u η:=by
  unfold MeasureTheory.convolution shortInteriorRect
  let E:=Icc (max (-u/2) (η-u/2)) (min (u/2) (η+u/2))
  have hF:(fun y:ℝ=> (ContinuousLinearMap.mul ℂ ℂ) ((Icc (-u/2) (u/2)).indicator (fun _:ℝ=>(1:ℂ)) y)
      ((Icc (-u/2) (u/2)).indicator (fun _:ℝ=>(1:ℂ)) (η-y)))=E.indicator (fun _:ℝ=>(1:ℂ)):=by
    funext y
    have hE:y∈E↔η-y∈Icc (-u/2) (u/2)∧y∈Icc (-u/2) (u/2):=by
      unfold E
      simp only [mem_Icc,max_le_iff,le_min_iff]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨by linarith,by linarith⟩,h1,h3⟩
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩
        exact ⟨⟨h3,by linarith⟩,h4,by linarith⟩
    by_cases h:y∈E
    · have hh:=hE.mp h
      simp only [hh.1,hh.2,h,indicator_of_mem,ContinuousLinearMap.mul_apply',mul_one]
    · by_cases h₁:η-y∈Icc (-u/2) (u/2)
      · have h₂:y∉Icc (-u/2) (u/2):=fun hh=>h (hE.mpr ⟨h₁,hh⟩)
        simp [h,h₁,h₂]
      · simp [h,h₁]
  rw [hF,integral_indicator (show MeasurableSet E from measurableSet_Icc),setIntegral_const,Measure.real]
  unfold E shortInteriorTriangle
  rw [Real.volume_Icc,ENNReal.toReal_ofReal',Complex.real_smul,mul_one]
  have hV:min (u/2) (η+u/2)-max (-u/2) (η-u/2)=u-|η|:=by
    by_cases hη:0≤η
    · rw [abs_of_nonneg hη,min_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    · have hη':η≤0:=le_of_not_ge hη
      rw [abs_of_nonpos hη',min_eq_right (by linarith),max_eq_left (by linarith)]
      ring
  -- volume uses ENNReal.ofReal of a signed length, hence max with zero
  simp only [hV]
  norm_cast
  by_cases h:|η|≤u
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr ((div_le_one hu).2 h))]
    field_simp
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),max_eq_left (sub_nonpos.mpr ((one_le_div hu).2 (le_of_not_ge h))),mul_zero]

end
end R532
