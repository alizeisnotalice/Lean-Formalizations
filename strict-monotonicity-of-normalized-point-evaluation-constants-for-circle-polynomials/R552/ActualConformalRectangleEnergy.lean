module
public import R552.ActualConformalRectangleMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set MeasureTheory Filter Topology
open scoped ENNReal

theorem actual_complex_vertical_derivative {f : ℂ→ℂ} {x y : ℝ} {v : ℂ}
    (hd : HasDerivAt f v ((x:ℂ)+(y:ℂ)*Complex.I)) :
    HasDerivAt (fun t : ℝ=>(f ((x:ℂ)+(t:ℂ)*Complex.I)).im) v.re y := by
  have hlin : HasDerivAt (fun t : ℝ=> (x:ℂ)+(t:ℂ)*Complex.I) Complex.I y := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=y)).mul_const Complex.I).const_add (x:ℂ)
  have H := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hlin
  have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y H
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.imCLM_apply,Complex.mul_im,Complex.I_re,Complex.I_im,one_mul,mul_zero,zero_mul,zero_add] at H'
  exact H'

theorem actual_complex_vertical_FTC {f f' : ℂ→ℂ} {a b c d : ℝ} (hcd : c≤d)
    (hd : ∀ z∈complexRectangle a b c d,HasDerivAt f (f' z) z)
    (hc : ContinuousOn f' (complexRectangle a b c d)) {x : ℝ} (hx : x∈Icc a b) :
    (∫ y in Icc c d,(f' ((x:ℂ)+(y:ℂ)*Complex.I)).re)=
      (f ((x:ℂ)+(d:ℂ)*Complex.I)).im-(f ((x:ℂ)+(c:ℂ)*Complex.I)).im := by
  have hin (y : ℝ) (hy : y∈Icc c d) : (x:ℂ)+(y:ℂ)*Complex.I∈complexRectangle a b c d := by
    simpa only [complexRectangle,mem_setOf_eq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add] using And.intro hx hy
  have hder (y : ℝ) (hy : y∈Icc c d) :
    HasDerivAt (fun t : ℝ=>(f ((x:ℂ)+(t:ℂ)*Complex.I)).im)
      (f' ((x:ℂ)+(y:ℂ)*Complex.I)).re y := actual_complex_vertical_derivative (hd _ (hin y hy))
  have hlin : Continuous (fun y : ℝ=>(x:ℂ)+(y:ℂ)*Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hci : ContinuousOn (fun y : ℝ=>(f' ((x:ℂ)+(y:ℂ)*Complex.I)).re) (Icc c d) :=
    Complex.continuous_re.comp_continuousOn (hc.comp hlin.continuousOn hin)
  have hI : IntervalIntegrable (fun y : ℝ=>(f' ((x:ℂ)+(y:ℂ)*Complex.I)).re) volume c d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hci.integrableOn_compact isCompact_Icc)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hcd]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hcd]) hI

theorem actual_conformal_rectangle_realDerivative_lower {f f' : ℂ→ℂ} {a b c d M : ℝ}
    (hab : a≤b) (hcd : c≤d)
    (hd : ∀ z∈complexRectangle a b c d,HasDerivAt f (f' z) z)
    (hc : ContinuousOn f' (complexRectangle a b c d))
    (hM : ∀ x∈Icc a b,M≤(f ((x:ℂ)+(d:ℂ)*Complex.I)).im-(f ((x:ℂ)+(c:ℂ)*Complex.I)).im) :
    (b-a)*M≤∫ z in complexRectangle a b c d,(f' z).re := by
  have hi : IntegrableOn (fun z=>(f' z).re) (complexRectangle a b c d) := (Complex.continuous_re.comp_continuousOn hc).integrableOn_compact (μ:=volume) (complexRectangle_compact a b c d)
  rw [complexRectangle_integral _ hi]
  have hf : ContinuousOn f (complexRectangle a b c d) := fun z hz=>(hd z hz).continuousAt.continuousWithinAt
  have hlin (y : ℝ) : Continuous (fun x : ℝ=>(x:ℂ)+(y:ℂ)*Complex.I) := Complex.continuous_ofReal.add continuous_const
  have hcon (y : ℝ) (hy : y∈Icc c d) :
      ContinuousOn (fun x : ℝ=>(f ((x:ℂ)+(y:ℂ)*Complex.I)).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (hf.comp (hlin y).continuousOn (fun x hx=>by
      simpa only [complexRectangle,mem_setOf_eq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add] using And.intro hx hy))
  have he : ∫ x in Icc a b,∫ y in Icc c d,(f' ((x:ℂ)+(y:ℂ)*Complex.I)).re=
    ∫ x in Icc a b,(f ((x:ℂ)+(d:ℂ)*Complex.I)).im-(f ((x:ℂ)+(c:ℂ)*Complex.I)).im := by
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun x hx=>actual_complex_vertical_FTC hcd hd hc hx
  rw [he]
  have h1 : IntegrableOn (fun _ : ℝ=>M) (Icc a b) := continuousOn_const.integrableOn_compact isCompact_Icc
  have h2 := ((hcon d ⟨hcd,le_rfl⟩).sub (hcon c ⟨le_rfl,hcd⟩ )).integrableOn_compact (μ:=volume) isCompact_Icc
  have H := setIntegral_mono_on h1 h2 measurableSet_Icc hM
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at H
  exact H

theorem actual_conformal_rectangle_energy_lower {f f' : ℂ→ℂ} {a b c d M s : ℝ}
    (hab : a≤b) (hcd : c≤d) (hs : 0≤s)
    (hd : ∀ z∈complexRectangle a b c d,HasDerivAt f (f' z) z)
    (hc : ContinuousOn f' (complexRectangle a b c d))
    (hInj : InjOn f (complexRectangle a b c d))
    (hM : ∀ x∈Icc a b,M≤(f ((x:ℂ)+(d:ℂ)*Complex.I)).im-(f ((x:ℂ)+(c:ℂ)*Complex.I)).im) :
    (b-a)*(2*s*M-s^2*(d-c))≤volume.real (f '' complexRectangle a b c d) := by
  let S := complexRectangle a b c d
  have hS := complexRectangle_compact a b c d
  have hN : IntegrableOn (fun z=>‖f' z‖^2) S := (hc.norm.pow 2).integrableOn_compact hS
  have hR : IntegrableOn (fun z=>(f' z).re) S := (Complex.continuous_re.comp_continuousOn hc).integrableOn_compact hS
  have h1 : IntegrableOn (fun z=>2*s*(f' z).re-s^2) S :=
    (hR.const_mul _).sub (continuousOn_const.integrableOn_compact hS)
  have hpoint (z : ℂ) : 2*s*(f' z).re-s^2≤‖f' z‖^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    nlinarith [sq_nonneg ((f' z).re-s),sq_nonneg (f' z).im]
  have hE := setIntegral_mono_on h1 hN hS.measurableSet (fun z _=>hpoint z)
  rw [integral_sub (hR.const_mul _) (continuousOn_const.integrableOn_compact hS),integral_const_mul,setIntegral_const,
    complexRectangle_realVolume hab hcd,smul_eq_mul,←actual_conformal_area_integral hS.measurableSet hd hInj hN] at hE
  have hB := actual_conformal_rectangle_realDerivative_lower hab hcd hd hc hM
  nlinarith [mul_le_mul_of_nonneg_left hB (show 0≤2*s by positivity)]

end R552
