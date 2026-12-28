module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set MeasureTheory Filter Topology
open scoped ENNReal

def complexRectangle (a b c d : ℝ) : Set ℂ :=
  {z| z.re∈Icc a b ∧ z.im∈Icc c d}

theorem complexRectangle_eq_image (a b c d : ℝ) :
    complexRectangle a b c d=Complex.measurableEquivRealProd.symm '' (Icc a b ×ˢ Icc c d) := by
  ext z
  constructor
  · intro hz
    exact ⟨(z.re,z.im),hz,by apply Complex.ext <;> rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact hu

theorem complexRectangle_compact (a b c d : ℝ) : IsCompact (complexRectangle a b c d) := by
  rw [complexRectangle_eq_image]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem complexRectangle_measurable (a b c d : ℝ) : MeasurableSet (complexRectangle a b c d) :=
  (complexRectangle_compact a b c d).measurableSet

theorem complexRectangle_volume (a b c d : ℝ) :
    volume (complexRectangle a b c d)=ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (Icc a b ×ˢ Icc c d)
  change volume (complexRectangle a b c d)=volume (Icc a b ×ˢ Icc c d) at h
  rw [h,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]

theorem complexRectangle_realVolume {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    volume.real (complexRectangle a b c d)=(b-a)*(d-c) := by
  rw [Measure.real,complexRectangle_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

theorem complexRectangle_integral (f : ℂ→ℝ) {a b c d : ℝ}
    (hf : IntegrableOn f (complexRectangle a b c d)) :
    ∫ z in complexRectangle a b c d,f z =
      ∫ x in Icc a b,∫ y in Icc c d,f ((x:ℂ)+(y:ℂ)*Complex.I) := by
  let e := Complex.measurableEquivRealProd.symm
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  rw [complexRectangle_eq_image] at hf ⊢
  have hi := (hm.integrableOn_image e.measurableEmbedding).mp hf
  rw [hm.setIntegral_image_emb e.measurableEmbedding]
  rw [Measure.volume_eq_prod] at hi ⊢
  change (∫ z in Icc a b ×ˢ Icc c d,(f ∘ e) z ∂((volume : Measure ℝ).prod volume))=_
  rw [setIntegral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  change f (e (x,y))=f ((x:ℂ)+(y:ℂ)*Complex.I)
  congr 1
  apply Complex.ext <;> simp [e,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem complex_derivative_real_det (v : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).det=‖v‖^2 := by
  rw [ContinuousLinearMap.det]
  change (((ContinuousLinearMap.toSpanSingleton ℂ v).toLinearMap).restrictScalars ℝ).det=‖v‖^2
  rw [LinearMap.det_restrictScalars]
  change Algebra.norm ℝ (ContinuousLinearMap.toSpanSingleton ℂ v).det=‖v‖^2
  rw [ContinuousLinearMap.det_toSpanSingleton,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]

theorem actual_conformal_area {f f' : ℂ→ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hd : ∀ z∈S,HasDerivAt f (f' z) z) (hi : InjOn f S) :
    volume (f '' S)=∫⁻ z in S,ENNReal.ofReal (‖f' z‖^2) := by
  let df (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (f' z)).restrictScalars ℝ
  have hd' (z : ℂ) (hz : z∈S) : HasFDerivWithinAt f (df z) S z :=
    ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hd' hi (fun _=>1)
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] at H
  rw [H]
  apply lintegral_congr
  intro z
  unfold df
  rw [complex_derivative_real_det,abs_of_nonneg (sq_nonneg _)]

theorem actual_conformal_area_integral {f f' : ℂ→ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hd : ∀ z∈S,HasDerivAt f (f' z) z) (hi : InjOn f S)
    (hI : IntegrableOn (fun z=>‖f' z‖^2) S) :
    volume.real (f '' S)=∫ z in S,‖f' z‖^2 := by
  rw [Measure.real,actual_conformal_area hS hd hi, ←integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z=>sq_nonneg ‖f' z‖) hI.aestronglyMeasurable]

end R552
