module
public import R552.ActualComparisonExponentTwo
public import R552.ActualComparisonEnergyLimits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonTwo_correction_zero_closed {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    {z : ℂ} (hx : 0<z.re) (hx' : z.re≤Real.pi) :
    actualComparisonCorrection n p z=0 := by
  rcases hx'.eq_or_lt with H|H
  · let u (i : ℕ) := z-Complex.ofReal ((1:ℝ)/(i+1))
    have hL : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have HH := (Complex.continuous_ofReal.tendsto 0).comp hL
      simpa [u] using HH.const_sub z
    have h3 : ∀ᶠ i in atTop,0<(u i).re :=
      ((Complex.continuous_re.tendsto z).comp hU).eventually_const_lt hx
    have h4 (i : ℕ) : (u i).re<Real.pi := by
      simp only [u,Complex.sub_re,Complex.ofReal_re,H]
      linarith [show (0:ℝ)<1/(i+1) by positivity]
    have hs : z∈actualComparisonFullStrip := ⟨hx,by linarith [Real.pi_pos]⟩
    have hc : ContinuousAt (actualComparisonCorrection n p) z :=
      ((actualComparisonFullL_analytic hn p hp.ge z hs).deriv.continuousAt).sub continuousAt_const
    apply tendsto_nhds_unique (hc.tendsto.comp hU)
    apply tendsto_const_nhds.congr'
    filter_upwards [h3] with i hi
    exact (actualComparisonTwo_correction_zero hn p hp ⟨hi,h4 i⟩).symm
  · exact actualComparisonTwo_correction_zero hn p hp ⟨hx,H⟩

theorem actualComparisonTwo_middle_angle {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    {eta : ℝ} (he : 0<eta) :
    Real.pi/2≤(actualComparisonChannel n hn p (actual_middle_node n).val eta).re := by
  let j := (actual_middle_node n).val
  have hj := actualComparisonMiddle_index hn
  let z := actualComparisonChannel n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj.1 hj.2 he
  have hr := actualComparisonChannel_realRange hn p hj.1 hj.2 he
  have hL := actualComparisonL_channel hn p hj.1 hj.2 he
  have hmid := actualComparisonMiddle_left hn p he
  change Real.pi/2≤z.re
  rcases hmid.eq_or_lt with h|h
  · change z.re=Real.pi at h
    rw [h]; linarith [Real.pi_pos]
  · have hS : z∈comparisonHalfStrip := ⟨hr.1,h⟩
    have H := actualComparisonTwo_displacement_zero hn p hp hS
    unfold actualComparisonDisplacement at H
    rw [actualComparisonReflectedL_upper_eq p hz,hL,actualComparisonC_two p hp] at H
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] at H
    rw [actualComparisonLambda_two n p hp] at H
    have hJ : (n+1:ℝ)≤4*j := by
      exact_mod_cast (show n+1≤4*j by unfold j actual_middle_node; simp; omega)
    have hP := Real.pi_pos
    have hEq : (n+1:ℝ)*z.re=(j:ℝ)*(2*Real.pi) := by
      field_simp [Real.pi_ne_zero] at H
      linarith
    by_contra! hb
    have hnR : 0<(n+1:ℝ) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hb hnR,mul_le_mul_of_nonneg_right hJ hP.le]

theorem actualComparisonTwo_chord_pos {z : ℂ} (hz : z∈upperHalfPlane) (hx : Real.pi/2≤z.re) (hx' : z.re≤Real.pi) :
    0<(actualComparisonChord z).re := by
  rw [actualComparisonChord_cos hz]
  have hc : Real.cos z.re≤0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx (hx'.trans (by linarith [Real.pi_pos]))
  have hC : 0<((2:ℂ)*(1-Complex.cos z)).re := by
    rw [Complex.mul_re,Complex.sub_re,(actual_complex_cos_parts z).1]
    norm_num
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (Real.cosh_pos z.im).le]
  rw [Complex.div_re]
  norm_num
  have hne : (2:ℂ)*(1-Complex.cos z)≠0 := by intro h; rw [h,Complex.zero_re] at hC; linarith
  have hh : 0<2*(1-(Complex.cos z).re) := by simpa [Complex.mul_re,Complex.sub_re] using hC
  have hne2 : 1-Complex.cos z≠0 := by intro h; apply hne; rw [h,mul_zero]
  exact div_pos hh (mul_pos (by norm_num) (Complex.normSq_pos.mpr hne2))

theorem actualComparisonTwo_middle_energy_derivative_pos {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2)
    {eta : ℝ} (he : 0<eta) :
    0<deriv (actualComparisonEnergyPath n hn p (actual_middle_node n).val) eta := by
  let j := (actual_middle_node n).val
  have hj := actualComparisonMiddle_index hn
  let z := actualComparisonChannel n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj.1 hj.2 he
  have hr := actualComparisonChannel_realRange hn p hj.1 hj.2 he
  have hx := actualComparisonTwo_middle_angle hn p hp he
  have hx' := actualComparisonMiddle_left hn p he
  have hw := actualComparisonTwo_correction_zero_closed hn p hp hr.1 hx'
  have hv := actualComparisonChannel_velocity_inv hn p hp.ge hj.1 hj.2 he
  rw [hw,add_zero] at hv
  have hC := actualComparisonTwo_chord_pos hz hx hx'
  have hl := actualComparisonLambda_pos n p
  have hR := (actual_uniformHeightR_range (by linarith [p.2] : 0<(p:ℝ)) he).2
  rw [(actualComparisonEnergyPath_derivative hn p hj.1 hj.2 he).deriv,hv]
  let C := actualComparisonChord z
  let l := actualComparisonLambda n p
  let R := uniformHeightR (p:ℝ) eta
  have hEq : C*(l:ℂ)⁻¹*(1-(l*R:ℝ)*(l:ℂ)⁻¹)=C*((1-R)/l:ℝ) := by
    push_cast
    field_simp [show (l:ℂ)≠0 from by exact_mod_cast hl.ne']
  change 0<(C*(l:ℂ)⁻¹*(1-(l*R:ℝ)*(l:ℂ)⁻¹)).re
  rw [hEq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_pos hC (div_pos (sub_pos.mpr hR) hl)

theorem actual_exponent_two_log_derivative_pos {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)=2) :
    0<deriv (fun q=>Real.log (denominator (n:ℝ) (circleMinimum n) q)) p := by
  let j := actual_middle_node n
  have hj := actualComparisonMiddle_index hn
  let E := actualComparisonEnergyPath n hn p j.val
  have hM : StrictMonoOn E (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro t ht
      exact (actualComparisonEnergyPath_derivative hn p hj.1 hj.2 ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact actualComparisonTwo_middle_energy_derivative_pos hn p hp ht
  have h0 := actualComparisonEnergy_at_zero hn p j hj.1 hj.2
  have hTop := actualComparisonEnergy_atTop hn p hj.1 hj.2
  have h01 : toothSlope n p*actualBoundaryPotential n p (toothNode n p j)≤E 1 := by
    apply le_of_tendsto h0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with t ht hlt
    exact hM.monotoneOn ht (by norm_num) hlt.le
  have h12 : E 1<E 2 := hM (by norm_num) (by norm_num) (by norm_num)
  have h2Top : E 2≤1/2 := by
    apply ge_of_tendsto hTop
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    exact hM.monotoneOn (by norm_num) (lt_of_lt_of_le (by norm_num) ht) ht
  have hp0 := toothSlope_pos n p
  have H : actualBoundaryPotential n p (toothNode n p j)<1/(2*toothSlope n p) := by
    apply (lt_div_iff₀ (by positivity : 0<2*toothSlope n p)).mpr
    nlinarith
  exact (mul_pos (by exact_mod_cast hn) (sub_pos.mpr H)).trans_le (actual_rootPotential_log_derivative_lower hn p)

end R552
