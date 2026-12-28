module
public import R552.ActualSmallForwardMidData
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForward_rectangle_identity {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {x Y : ℝ} (hx : 0<x) (hxa : x<(n+1:ℝ)/2) (hY : 0<Y) :
    ∫ y in Ioc 0 Y,-(smallForwardFullH n hn p ((x:ℂ)+(y:ℂ)*Complex.I)).re =
      ∫ s in Ioc x ((n+1:ℝ)/2),(smallForwardFullH n hn p ((s:ℂ)+(Y:ℂ)*Complex.I)).im := by
  let a := (n+1:ℝ)/2
  let F := smallForwardFullH n hn p
  let z : ℂ := x
  let w : ℂ := (a:ℂ)+(Y:ℂ)*Complex.I
  have hwr : w.re=a := by simp [w,Complex.add_re,Complex.mul_re]
  have hwi : w.im=Y := by simp [w,Complex.add_im,Complex.mul_im]
  have hD : DifferentiableOn ℂ F (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    intro u hu
    change u.re∈uIcc z.re w.re ∧ u.im∈uIcc z.im w.im at hu
    have HH := hu.1
    rw [show z.re=x by simp [z],hwr,uIcc_of_le hxa.le] at HH
    exact (smallForwardFullH_analytic hn p hp u ⟨hx.trans_le HH.1,HH.2.trans_lt (by linarith [show 0≤(n:ℝ) by positivity])⟩).differentiableAt.differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hD
  rw [show z.re=x by simp [z],show z.im=0 by simp [z],hwr,hwi] at h
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  rw [intervalIntegral.integral_of_le hxa.le,intervalIntegral.integral_of_le hxa.le,
    intervalIntegral.integral_of_le hY.le,intervalIntegral.integral_of_le hY.le] at h
  have hb (s : ℝ) (hs : s∈Icc x a) : (s:ℂ)∈smallForwardStrip n :=
    ⟨by simpa using hx.trans_le hs.1,by simp; unfold a at hs; linarith [hs.2]⟩
  have ht (s : ℝ) (hs : s∈Icc x a) : (s:ℂ)+(Y:ℂ)*Complex.I∈smallForwardStrip n := by
    have H := hb s hs
    simpa [smallForwardStrip,Complex.add_re,Complex.mul_re] using H
  have hv (t : ℝ) (ht : t∈Icc 0 Y) : (a:ℂ)+(t:ℂ)*Complex.I∈smallForwardStrip n := by
    simp [smallForwardStrip,Complex.add_re,Complex.mul_re,a]; linarith [show 0≤(n:ℝ) by positivity]
  have hl (t : ℝ) (ht : t∈Icc 0 Y) : (x:ℂ)+(t:ℂ)*Complex.I∈smallForwardStrip n := by
    simpa [smallForwardStrip,Complex.add_re,Complex.mul_re] using hb x ⟨le_rfl,hxa.le⟩
  have hC (c : ℝ) : Continuous (fun t : ℝ=>(c:ℂ)+(t:ℂ)*Complex.I) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hCt (c : ℝ) : Continuous (fun t : ℝ=>(t:ℂ)+(c:ℂ)*Complex.I) := Complex.continuous_ofReal.add continuous_const
  have hbi : IntegrableOn (fun s:ℝ=>F s) (Ioc x a) := by
    apply ((smallForwardFullH_analytic hn p hp).continuousOn.comp Complex.continuous_ofReal.continuousOn hb).integrableOn_Icc.mono_set
    exact Ioc_subset_Icc_self
  have hti : IntegrableOn (fun s:ℝ=>F ((s:ℂ)+(Y:ℂ)*Complex.I)) (Ioc x a) :=
    (((smallForwardFullH_analytic hn p hp).continuousOn.comp (hCt Y).continuousOn ht).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hvi : IntegrableOn (fun s:ℝ=>F ((a:ℂ)+(s:ℂ)*Complex.I)) (Ioc 0 Y) :=
    (((smallForwardFullH_analytic hn p hp).continuousOn.comp (hC a).continuousOn hv).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hli : IntegrableOn (fun s:ℝ=>F ((x:ℂ)+(s:ℂ)*Complex.I)) (Ioc 0 Y) :=
    (((smallForwardFullH_analytic hn p hp).continuousOn.comp (hC x).continuousOn hl).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have H := congrArg Complex.im h
  simp only [Complex.add_im,Complex.sub_im,smul_eq_mul,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.zero_im] at H
  change RCLike.im (∫ s in Ioc x a,F (s:ℂ))-RCLike.im (∫ s in Ioc x a,F ((s:ℂ)+(Y:ℂ)*Complex.I))+
    RCLike.re (∫ y in Ioc 0 Y,F ((a:ℂ)+(y:ℂ)*Complex.I))-RCLike.re (∫ y in Ioc 0 Y,F ((x:ℂ)+(y:ℂ)*Complex.I))=0 at H
  rw [←integral_im hbi,←integral_im hti,←integral_re hvi,←integral_re hli] at H
  change (∫ s in Ioc x a,(F (s:ℂ)).im)-(∫ s in Ioc x a,(F ((s:ℂ)+(Y:ℂ)*Complex.I)).im)+
    (∫ y in Ioc 0 Y,(F ((a:ℂ)+(y:ℂ)*Complex.I)).re)-(∫ y in Ioc 0 Y,(F ((x:ℂ)+(y:ℂ)*Complex.I)).re)=0 at H
  have hbottom : ∫ s in Ioc x a,(F (s:ℂ)).im=0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun _=>0) (fun s hs=>smallForwardFullH_bottom_real hn p hp
      ⟨hx.trans hs.1,hs.2.trans_lt (by unfold a; linarith [show 0≤(n:ℝ) by positivity])⟩)]
    simp
  have hright : ∫ y in Ioc 0 Y,(F ((a:ℂ)+(y:ℂ)*Complex.I)).re=0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun _=>0) (fun y _=>smallForwardFullH_midline_re hn p hp
      (by simp [a,Complex.add_re,Complex.mul_re]))]
    simp
  rw [hbottom,hright] at H
  change (∫ y in Ioc 0 Y,-(F ((x:ℂ)+(y:ℂ)*Complex.I)).re)=_
  rw [integral_neg]
  linarith

end R552
