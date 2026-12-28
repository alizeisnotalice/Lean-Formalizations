module
public import R552.ActualComparisonFullStripSign
public import R552.ActualComparisonClosedSector
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonL_two_seam {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2) {y : ℝ} (hy : 0<y) :
    (actualComparisonL n p ((y:ℂ)*Complex.I)).re=0 := by
  let z := (y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.mul_im,hy]
  have hdom := actualComparisonL_domain hn p hp.ge hz (by simp [z,Complex.mul_re]) (by simp [z,Complex.mul_re,Real.pi_pos.le])
  let u := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)
  have hu := uniformToothInverse_right p.2 hdom
  have huy : 0<u.im := hu.1
  let f (x : ℝ) := (uniformToothMap (p:ℝ) ((x:ℂ)+(u.im:ℂ)*Complex.I)).re
  have hm := uniformToothMap_horizontal_strictMono p.2 huy
  have h0 : f 0=0 := by
    unfold f
    rw [Complex.ofReal_zero,zero_add,uniformToothMap_axis p.2 huy]
    simp [uniformOffset,hp]
  have hU : f u.re=0 := by
    unfold f
    rw [show (u.re:ℂ)+(u.im:ℂ)*Complex.I=u by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im],
      hu.2]
    exact actualToothMap_axis (n:=n) p hy
  have hz' : u.re=0 := hm.injective (hU.trans h0.symm)
  unfold actualComparisonL
  change (u/(2*Real.pi:ℝ)).re=0
  rw [Complex.div_ofReal_re,hz',zero_div]

theorem actualComparisonC_two (p : StrictExponent) (hp : (p:ℝ)=2) : actualComparisonC p=0 := by
  unfold actualComparisonC; rw [hp]; ring

theorem actualComparisonLambda_two (n : ℕ) (p : StrictExponent) (hp : (p:ℝ)=2) :
    actualComparisonLambda n p=(n+1:ℝ)/(2*Real.pi) := by
  unfold actualComparisonLambda toothSlope
  rw [hp]; ring

theorem actualComparisonTwo_positive_edge {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    (x : ℝ) (hx : x=0 ∨ x=Real.pi) {y : ℝ} (hy : 0<y) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re)
      (𝓝[comparisonHalfStrip] ((x:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  let z := (x:ℂ)+(y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.add_im,Complex.mul_im,hy]
  have h0 : 0≤z.re := by rcases hx with h|h <;> simp [z,Complex.add_re,Complex.mul_re,h,Real.pi_pos.le]
  have h1 : z.re≤2*Real.pi := by rcases hx with h|h <;> simp [z,Complex.add_re,Complex.mul_re,h] <;> linarith [Real.pi_pos]
  have hdom := actualComparisonL_domain hn p hp.ge hz h0 h1
  have HC : ContinuousAt (fun w=>(actualComparisonL n p w-(actualComparisonLambda n p:ℝ)*w-(actualComparisonC p:ℝ)).re) z :=
    Complex.continuous_re.continuousAt.comp (((actualComparisonL_derivative hn p hz hdom).continuousAt.sub
      (continuous_const.mul continuous_id).continuousAt).sub continuousAt_const)
  have H := HC.continuousWithinAt (s:=comparisonHalfStrip)
  change Tendsto _ _ (𝓝 ((actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re)) at H
  have he : (actualComparisonL n p z-(actualComparisonLambda n p:ℝ)*z-(actualComparisonC p:ℝ)).re=0 := by
    rw [actualComparisonC_two p hp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rcases hx with h|h
    · unfold z
      rw [h]
      simp only [Complex.ofReal_zero,zero_add,Complex.mul_re,Complex.I_re,mul_zero,Complex.ofReal_im,zero_mul,sub_zero]
      exact actualComparisonL_two_seam hn p hp hy
    · unfold z
      rw [h,actualComparisonL_midline hn p hp.ge hy,actualComparisonLambda_two n p hp]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]
      field_simp [Real.pi_ne_zero]; ring
  rw [he] at H
  apply H.congr'
  have hU : ∀ᶠ w in 𝓝[comparisonHalfStrip] z,w∈upperHalfPlane :=
    mem_nhdsWithin_of_mem_nhds (actual_upperHalfPlane_open.mem_nhds hz)
  filter_upwards [hU] with w hw
  unfold actualComparisonDisplacement
  rw [actualComparisonReflectedL_upper_eq p hw]

theorem actualComparisonTwo_edge {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    (x : ℝ) (hx : x=0 ∨ x=Real.pi) (y : ℝ) (hy : y≠0) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re)
      (𝓝[comparisonHalfStrip] ((x:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  rcases lt_or_gt_of_ne hy with h|h
  · have H := actualComparisonTwo_positive_edge hn p hp x hx (y := -y) (by linarith)
    have hc : conj ((x:ℂ)+(y:ℂ)*Complex.I)=(x:ℂ)+((-y:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    have hT := comparisonHalfStrip_conj_tendsto ((x:ℂ)+(y:ℂ)*Complex.I)
    rw [hc] at hT
    apply (H.comp hT).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact actualComparisonDisplacement_conj_re hn p hp.ge hz
  · exact actualComparisonTwo_positive_edge hn p hp x hx h

theorem actualComparisonTwo_displacement_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (actualComparisonDisplacement n p z).re=0 := by
  let F := actualComparisonDisplacement n p
  let B := (n+1:ℝ) + |actualComparisonLambda n p| * Real.pi + |actualComparisonC p|
  have hF := actualComparisonDisplacement_analytic hn p hp.ge
  have hB : ∀ w∈comparisonHalfStrip, |(F w).re|≤B := actualComparisonDisplacement_bounded hn p hp.ge
  have hbd (v : ℂ) (hv : v.re∈({0,Real.pi}:Set ℝ)) (h0 : v≠0) (hπ : v≠(Real.pi:ℂ)) :
      Tendsto (fun w=>(F w).re) (𝓝[comparisonHalfStrip] v) (𝓝 0) := by
    have he : v=(v.re:ℂ)+(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    have hx : v.re=0 ∨ v.re=Real.pi := by simpa using hv
    have hy : v.im≠0 := by
      intro H
      rcases hx with h|h
      · exact h0 (Complex.ext (by simpa using h) (by simpa using H))
      · exact hπ (Complex.ext (by simpa using h) (by simpa using H))
    rw [he]
    exact actualComparisonTwo_edge hn p hp v.re hx v.im hy
  have hpos := stripTwoCorner_minimum (F:=F) hF (fun w hw=>(abs_le.mp (hB w hw)).1)
    (fun v hv h0 hπ e he=>(hbd v hv h0 hπ).eventually_const_lt (by linarith : -e<0) |>.mono fun _ H=>H.le) hz
  have hneg := stripTwoCorner_minimum (F:=fun w=>-F w) (C:=B) (fun w hw=>(hF w hw).neg)
    (fun w hw=>by rw [Complex.neg_re]; linarith [(abs_le.mp (hB w hw)).2])
    (fun v hv h0 hπ e he=>by filter_upwards [(hbd v hv h0 hπ).eventually_lt_const he] with w hw; rw [Complex.neg_re]; linarith) hz
  rw [Complex.neg_re] at hneg
  change (F z).re=0
  linarith

theorem actualComparisonTwo_correction_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    actualComparisonCorrection n p z=0 := by
  have hS : z∈actualComparisonFullStrip := ⟨hz.1,hz.2.trans (by linarith [Real.pi_pos])⟩
  have hF := (actualComparisonFullL_differentiable hn p hp.ge hS).hasDerivAt
  have hd : HasDerivAt (actualComparisonDisplacement n p) (actualComparisonCorrection n p z) z := by
    unfold actualComparisonCorrection actualComparisonDisplacement
    simpa using (hF.sub ((hasDerivAt_id z).const_mul ((actualComparisonLambda n p:ℝ):ℂ))).sub_const ((actualComparisonC p:ℝ):ℂ)
  exact actual_analytic_derivative_eq_of_re_eq comparisonHalfStrip_open hz hd (hasDerivAt_const z (0:ℂ))
    (fun w hw=>by rw [actualComparisonTwo_displacement_zero hn p hp hw,Complex.zero_re])

end R552
