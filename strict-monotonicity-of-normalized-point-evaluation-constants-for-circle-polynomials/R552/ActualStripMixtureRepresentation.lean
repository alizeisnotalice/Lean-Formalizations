module
public import R552.ActualStripTwoCornerUniqueness
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualStripMixture_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    AnalyticOnNhd ℂ (actualStripMixture n p) comparisonHalfStrip := by
  apply DifferentiableOn.analyticOnNhd _ comparisonHalfStrip_open
  intro z hz
  exact (actualStripMixture_hasDerivAt hn p hp hz).differentiableAt.differentiableWithinAt

theorem actualStripMixture_re_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {F : ℂ→ℂ} (hF : AnalyticOnNhd ℂ F comparisonHalfStrip)
    {B : ℝ} (hB : ∀ z∈comparisonHalfStrip, |(F z).re|≤B)
    (hleft : ∀ y : ℝ,y≠0 → Tendsto (fun z=>(F z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (actualSeamXi0 n p |y|-actualComparisonC p)))
    (hright : ∀ y : ℝ,y≠0 → Tendsto (fun z=>(F z).re) (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (F z).re=(actualStripMixture n p z).re := by
  let M := actualStripMixture n p
  let D (z : ℂ) := F z-M z
  have hD : AnalyticOnNhd ℂ D comparisonHalfStrip := fun w hw=>(hF w hw).sub (actualStripMixture_analytic hn p hp w hw)
  have hbound (w : ℂ) (hw : w∈comparisonHalfStrip) : |(D w).re|≤B+actualComparisonC p := by
    unfold D
    rw [Complex.sub_re]
    exact (abs_sub _ _).trans (add_le_add (hB w hw) (actualStripMixture_re_bounded hn p hp hw))
  have hdb (v : ℂ) (hv : v.re∈({0,Real.pi}:Set ℝ)) (h0 : v≠0) (hπ : v≠(Real.pi:ℂ)) :
      Tendsto (fun w=>(D w).re) (𝓝[comparisonHalfStrip] v) (𝓝 0) := by
    rcases hv with h|h
    · have hv0 : v.re=0 := h
      have hv' : v=(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hv0,Complex.mul_re,Complex.mul_im]
      have hi : v.im≠0 := by intro he; apply h0; rw [hv',he]; simp
      rw [hv']
      have H := (hleft v.im hi).sub (actualStripMixture_re_left_limit hn p hp v.im)
      rw [sub_self] at H
      exact H
    · have hvπ : v.re=Real.pi := h
      have hv' : v=(Real.pi:ℂ)+(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hvπ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      have hi : v.im≠0 := by intro he; apply hπ; rw [hv',he]; simp
      rw [hv']
      have H := (hright v.im hi).sub (actualStripMixture_re_right_limit hn p hp v.im)
      rw [sub_self] at H
      exact H
  have hpos : 0≤(D z).re := stripTwoCorner_minimum hD (fun w hw=>(abs_le.mp (hbound w hw)).1)
    (fun v hv h0 hπ ε hε=>(hdb v hv h0 hπ).eventually_const_lt (by linarith : -ε<0) |>.mono (fun w hw=>hw.le)) hz
  have hneg : 0≤(-D z).re := by
    apply stripTwoCorner_minimum (F:=fun w=> -D w) (C:=B+actualComparisonC p) (fun w hw=>(hD w hw).neg)
      (fun w hw=>by rw [Complex.neg_re]; linarith [(abs_le.mp (hbound w hw)).2]) _ hz
    intro v hv h0 hπ ε hε
    have H := (hdb v hv h0 hπ).eventually_lt_const hε
    filter_upwards [H] with w hw
    rw [Complex.neg_re]
    linarith
  unfold D at hpos hneg
  rw [Complex.sub_re] at hpos
  rw [Complex.neg_re,Complex.sub_re] at hneg
  linarith

theorem actual_analytic_derivative_eq_of_re_eq {F G : ℂ→ℂ} {S : Set ℂ} (hS : IsOpen S)
    {z : ℂ} (hz : z∈S) {a b : ℂ} (hF : HasDerivAt F a z) (hG : HasDerivAt G b z)
    (hEq : ∀ w∈S,(F w).re=(G w).re) : a=b := by
  let D (w : ℂ) := F w-G w
  have hd : HasDerivAt D (a-b) z := hF.sub hG
  have hzero (w : ℂ) (hw : w∈S) : (D w).re=0 := by unfold D; rw [Complex.sub_re,hEq w hw,sub_self]
  have hlin (v : ℂ) : HasDerivAt (fun t : ℝ=>z+(t:ℂ)*v) v 0 := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul,zero_add] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=0)).mul_const v).const_add z
  have hder (v : ℂ) : HasDerivAt (fun t : ℝ=>(D (z+(t:ℂ)*v)).re) ((a-b)*v).re 0 := by
    have hda : HasDerivAt D (a-b) (z+(0:ℂ)*v) := by simpa only [zero_mul,add_zero] using hd
    have H := (hda.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0:ℝ) (hlin v)
    have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) H
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.reCLM_apply] at H'
    rw [mul_comm v (a-b)] at H'
    exact H'
  have hV (v : ℂ) : ((a-b)*v).re=0 := by
    have h : HasDerivAt (fun t : ℝ=>(D (z+(t:ℂ)*v)).re) 0 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      have H : ContinuousAt (fun t : ℝ=>z+(t:ℂ)*v) 0 := (hlin v).continuousAt
      have hv := H.tendsto.eventually_mem (show S∈𝓝 (z+(0:ℂ)*v) from by simpa using hS.mem_nhds hz)
      filter_upwards [hv] with t ht
      exact hzero _ ht
    exact (hder v).unique h
  have hr := hV 1
  have hi := hV Complex.I
  rw [mul_one,Complex.sub_re] at hr
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sub_im,mul_zero,mul_one,zero_sub] at hi
  exact Complex.ext (by linarith) (by linarith)

end R552
