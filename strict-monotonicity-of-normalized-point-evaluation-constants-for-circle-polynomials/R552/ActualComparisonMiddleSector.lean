module
public import R552.ActualComparisonFullStripSign
public import R552.ActualComparisonPathDerivative
public import R552.ActualRootPotentialReduction
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualComparisonLambda_pos (n : ℕ) (p : StrictExponent) : 0<actualComparisonLambda n p :=
  div_pos (toothSlope_pos n p) (mul_pos Real.pi_pos (by linarith [p.2]))

theorem actualComparisonMiddle_index {n : ℕ} (hn : 0<n) :
    1≤(actual_middle_node n).val ∧ (actual_middle_node n).val≤n := by
  change 1≤(n+1)/2 ∧ (n+1)/2≤n
  omega

theorem actualToothMap_midline_re {n : ℕ} (p : StrictExponent) {y : ℝ} (hy : 0<y) :
    (actualToothMap n p ((Real.pi:ℂ)+(y:ℂ)*Complex.I)).re=toothPeriod n p/2 := by
  let z := (Real.pi:ℂ)+(y:ℂ)*Complex.I
  have hz : z∈upperHalfPlane := by simp [z,upperHalfPlane,Complex.add_im,Complex.mul_im,hy]
  have H := actualToothMap_mid_reflect (n:=n) p hz
  have he : ((2*Real.pi:ℝ):ℂ)-conj z=z := by
    apply Complex.ext <;> simp [z,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he] at H
  have HH := congrArg Complex.re H
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at HH
  change (actualToothMap n p z).re=_
  linarith

theorem actualComparisonMiddle_left {n : ℕ} (hn : 0<n) (p : StrictExponent) {eta : ℝ} (he : 0<eta) :
    (actualComparisonChannel n hn p (actual_middle_node n).val eta).re≤Real.pi := by
  let j := (actual_middle_node n).val
  have hj := actualComparisonMiddle_index hn
  let z := actualComparisonChannel n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj.1 hj.2 he
  have hT : (actualToothMap n p z).re=actualChannelX p j := by
    unfold z actualComparisonChannel
    rw [(actualToothInverse_right hn p (actualComparisonChannel_domain p hj.1 hj.2 he)).2,actualUniformChannel_re p j he]
  have hjb : 2*(j:ℝ)≤n+1 := by exact_mod_cast (show 2*j≤n+1 by unfold j actual_middle_node; simp; omega)
  have hX : actualChannelX p j≤toothPeriod n p/2 := by
    unfold actualChannelX uniformOffset uniformPeriod
    rw [actual_toothPeriod_eq]
    nlinarith [mul_le_mul_of_nonneg_right hjb (show 0≤Real.pi*(p:ℝ) by positivity [p.2])]
  have hm := actual_toothMap_horizontal_strictMono hn p (show 0<z.im from hz)
  have hZ : (z.re:ℂ)+(z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hb := actualToothMap_midline_re (n:=n) p (show 0<z.im from hz)
  apply hm.le_iff_le.mp
  rw [hZ,hT,hb]
  exact hX

theorem actualComparisonMiddle_angle {n : ℕ} (hn : 0<n) (hn2 : n≠2) (p : StrictExponent) (hp : 2<(p:ℝ))
    {eta : ℝ} (he : 0<eta) :
    3*Real.pi/4<(actualComparisonChannel n hn p (actual_middle_node n).val eta).re := by
  let j := (actual_middle_node n).val
  have hj := actualComparisonMiddle_index hn
  let z := actualComparisonChannel n hn p j eta
  have hz := actualComparisonChannel_upper hn p hj.1 hj.2 he
  have hr := actualComparisonChannel_realRange hn p hj.1 hj.2 he
  have hL := actualComparisonL_channel hn p hj.1 hj.2 he
  have hmid := actualComparisonMiddle_left hn p he
  change 3*Real.pi/4<z.re
  rcases hmid.eq_or_lt with h|h
  · change z.re=Real.pi at h
    rw [h]; linarith [Real.pi_pos]
  · have hS : z∈comparisonHalfStrip := ⟨hr.1,h⟩
    have H := actualComparisonDisplacement_nonpos hn p hp hS
    unfold actualComparisonDisplacement at H
    rw [actualComparisonReflectedL_upper_eq p hz,hL] at H
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero] at H
    have hJ : (j:ℝ)≤actualComparisonLambda n p*z.re+actualComparisonC p := by linarith
    have hnpar : (2*j=n+1) ∨ (2*j=n) := by unfold j actual_middle_node; simp; omega
    have hp0 : 0<(p:ℝ) := by linarith
    have hb : 0<actualComparisonLambda n p := actualComparisonLambda_pos n p
    have hA : actualComparisonLambda n p*(3*Real.pi/4)+actualComparisonC p<(j:ℝ) := by
      unfold actualComparisonLambda actualComparisonC toothSlope
      have hP := Real.pi_pos
      have heq : (1+(n:ℝ)*p/2)/(Real.pi*p)*(3*Real.pi/4)=3*(1+(n:ℝ)*p/2)/(4*p) := by field_simp [hP.ne',hp0.ne']
      rw [heq]
      apply (lt_of_mul_lt_mul_right ?_ hp0.le)
      field_simp [hp0.ne']
      rcases hnpar with H|H
      · have hH : 2*(j:ℝ)=n+1 := by exact_mod_cast H
        have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
        nlinarith [mul_pos hn0 hp0]
      · have hH : 2*(j:ℝ)=n := by exact_mod_cast H
        have hn4 : 4≤n := by omega
        have hnR : (4:ℝ)≤n := by exact_mod_cast hn4
        nlinarith [mul_nonneg (sub_nonneg.mpr hnR) hp0.le]
    exact lt_of_not_ge fun hbad => by linarith [mul_le_mul_of_nonneg_left hbad hb.le]

end R552
