module
public import R552.ActualComparisonMiddleSector
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonCorrection (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
  deriv (actualComparisonFullL n p) z-(actualComparisonLambda n p:ℝ)

theorem fourthCone_closed : IsClosed {z : ℂ | FourthCone z} :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_im.neg Complex.continuous_re))

theorem actualComparisonCorrection_hasDeriv {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (hz : z∈actualComparisonFullStrip) (hy : z∈upperHalfPlane) :
    HasDerivAt (actualComparisonL n p) ((actualComparisonLambda n p:ℝ)+actualComparisonCorrection n p z) z := by
  have hf := (actualComparisonFullL_differentiable hn p hp hz).hasDerivAt
  have H : HasDerivAt (actualComparisonL n p) (deriv (actualComparisonFullL n p) z) z := by
    apply hf.congr_of_eventuallyEq
    filter_upwards [actual_upperHalfPlane_open.mem_nhds hy] with w hw
    exact (actualComparisonReflectedL_upper_eq p hw).symm
  have E : ((actualComparisonLambda n p:ℝ):ℂ)+actualComparisonCorrection n p z=deriv (actualComparisonFullL n p) z := by
    unfold actualComparisonCorrection; ring
  rwa [E]

theorem actualComparisonCorrection_fourth {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hx : 3*Real.pi/4<z.re) (hx' : z.re< Real.pi) (hy : z∈upperHalfPlane) :
    FourthCone (actualComparisonCorrection n p z) := by
  have hS : z∈comparisonHalfStrip := ⟨by linarith [Real.pi_pos],hx'⟩
  have hFull : z∈actualComparisonFullStrip := ⟨hS.1,hx'.trans (by linarith [Real.pi_pos])⟩
  have h1 := actualComparisonL_mixture_derivative hn p hp hS hy
  have h2 := actualComparisonCorrection_hasDeriv hn p hp.le hFull hy
  have H := h2.unique h1
  have E : actualComparisonCorrection n p z=actualStripMixtureDerivative n p z := add_left_cancel H
  rw [E]
  exact actualStripMixtureDerivative_fourthCone hn p hp hS hx (show 0<z.im from hy).le

theorem actualComparisonCorrection_closed_fourth {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hx : 3*Real.pi/4<z.re) (hx' : z.re≤Real.pi) (hy : z∈upperHalfPlane) :
    FourthCone (actualComparisonCorrection n p z) := by
  rcases hx'.eq_or_lt with H|H
  · let u (i : ℕ) := z-Complex.ofReal ((1:ℝ)/(i+1))
    have hL : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := (Complex.continuous_ofReal.tendsto 0).comp hL
      simpa [u] using H.const_sub z
    have h3 : ∀ᶠ i in atTop,3*Real.pi/4<(u i).re :=
      ((Complex.continuous_re.tendsto z).comp hU).eventually_const_lt hx
    have h4 (i : ℕ) : (u i).re<Real.pi := by
      simp only [u,Complex.sub_re,Complex.ofReal_re,H]
      linarith [show (0:ℝ)<1/(i+1) by positivity]
    have h5 (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      have h : 0<z.im := hy
      simpa only [u,Complex.sub_im,Complex.ofReal_im,sub_zero] using h
    have hs : z∈actualComparisonFullStrip := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    have hc : ContinuousAt (actualComparisonCorrection n p) z :=
      ((actualComparisonFullL_analytic hn p hp.le z hs).deriv.continuousAt).sub continuousAt_const
    apply fourthCone_closed.mem_of_tendsto (hc.tendsto.comp hU)
    filter_upwards [h3] with i hi
    exact actualComparisonCorrection_fourth hn p hp hi (h4 i) (h5 i)
  · exact actualComparisonCorrection_fourth hn p hp hx H hy

theorem actualComparisonChannel_velocity_inv {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {j : ℕ} (hj : 1≤j) (hj' : j≤n) {eta : ℝ} (he : 0<eta) :
    actualChannelVelocity n hn p j eta=
      (((actualComparisonLambda n p:ℝ):ℂ)+actualComparisonCorrection n p (actualComparisonChannel n hn p j eta))⁻¹ := by
  let z := actualComparisonChannel n hn p j eta
  let l := ((actualComparisonLambda n p:ℝ):ℂ)+actualComparisonCorrection n p z
  let v := actualChannelVelocity n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj hj' he
  have hr := actualComparisonChannel_realRange hn p hj hj' he
  have hd := actualComparisonChannel_derivative hn p hj hj' he
  have hL := actualComparisonCorrection_hasDeriv hn p hp (show z∈actualComparisonFullStrip from hr) hz
  have h := (hL.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt eta hd
  have hlin : HasDerivAt (fun t : ℝ=>((j:ℝ):ℂ)+(t:ℂ)*Complex.I) Complex.I eta := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=eta)).mul_const Complex.I).const_add ((j:ℝ):ℂ)
  have hh : HasDerivAt (actualComparisonL n p ∘ actualComparisonChannel n hn p j) Complex.I eta := by
    apply hlin.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds he] with t ht
    exact actualComparisonL_channel hn p hj hj' ht
  have hE := h.unique hh
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at hE
  have hprod : v*l=1 := by
    apply (mul_left_cancel₀ Complex.I_ne_zero)
    simpa only [mul_one,mul_assoc] using hE
  change v=l⁻¹
  exact eq_inv_of_mul_eq_one_left hprod

theorem actualComparisonChord_fourth {z : ℂ} (hz : z∈upperHalfPlane) (hx : 3*Real.pi/4<z.re) (hx' : z.re≤Real.pi) :
    StrictFourthCone (actualComparisonChord z) := by
  rw [actualComparisonChord_cos hz]
  have H := actual_largeSector_denominator hx hx' (show 0<z.im from hz).le (by norm_num : (0:ℝ)<1)
  have hh := positive_real_over_upper_cone (by norm_num : 0<(1/2:ℝ)) H.1 H.2.1 H.2.2
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,div_div] at hh
  exact hh

theorem actualComparisonMiddle_energy_derivative_pos {n : ℕ} (hn : 0<n) (hn2 : n≠2) (p : StrictExponent) (hp : 2<(p:ℝ))
    {eta : ℝ} (he : 0<eta) :
    0<deriv (actualComparisonEnergyPath n hn p (actual_middle_node n).val) eta := by
  let j := (actual_middle_node n).val
  have hj := actualComparisonMiddle_index hn
  let z := actualComparisonChannel n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj.1 hj.2 he
  have hx := actualComparisonMiddle_angle hn hn2 p hp he
  have hx' := actualComparisonMiddle_left hn p he
  have hv := actualComparisonChannel_velocity_inv hn p hp.le hj.1 hj.2 he
  have hC := actualComparisonChord_fourth hz hx hx'
  have hW := actualComparisonCorrection_closed_fourth hn p hp hx hx' hz
  have hl := actualComparisonLambda_pos n p
  have hR := (actual_uniformHeightR_range (by linarith [p.2] : 0<(p:ℝ)) he).2
  rw [(actualComparisonEnergyPath_derivative hn p hj.1 hj.2 he).deriv,hv]
  let W := actualComparisonCorrection n p z
  let l := ((actualComparisonLambda n p:ℝ):ℂ)+W
  let C := actualComparisonChord z
  have hne : l≠0 := by
    intro H
    have hr := congrArg Complex.re H
    simp only [l,Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    linarith [hW.1]
  have heq : C*l⁻¹*(1-(actualComparisonLambda n p*uniformHeightR (p:ℝ) eta:ℝ)*l⁻¹)=
      (((actualComparisonLambda n p*(1-uniformHeightR (p:ℝ) eta):ℝ):ℂ)+W)*C/l^2 := by
    push_cast
    field_simp [hne]
    unfold l
    ring
  change 0<(C*l⁻¹*(1-(actualComparisonLambda n p*uniformHeightR (p:ℝ) eta:ℝ)*l⁻¹)).re
  rw [heq]
  exact actual_large_exponent_sector_receiver hl hR hW hC

end R552
