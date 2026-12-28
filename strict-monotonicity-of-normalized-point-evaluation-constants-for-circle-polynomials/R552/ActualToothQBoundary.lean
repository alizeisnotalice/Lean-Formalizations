module
public import R552.ActualToothHarmonicQ
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial InnerProductSpace
open scoped ENNReal BigOperators ComplexConjugate

theorem stripCayley_re (v : ℂ) : (stripCayley v).re=2*v.im/‖1+v‖^2 := by
  unfold stripCayley
  rw [Complex.mul_re]
  simp only [Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub]
  ring

theorem stripTan_real_positive {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) :
    0<(stripTan (t:ℂ)).re ∧ (stripTan (t:ℂ)).im=0 := by
  let v := periodicExp ((t:ℂ)/2)
  have hv : ‖v‖=1 := by
    change ‖periodicExp ((t:ℂ)/2)‖=1
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_div]
    exact periodicExp_real_unit _
  have hVi : 0<v.im := by
    unfold v periodicExp
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.exp_mul_I]
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,one_mul,mul_one,zero_add,add_zero,
      ←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_re,Complex.ofReal_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hV : 1+v≠0 := by
    intro h
    have he : v=-1 := by linear_combination h
    rw [he,Complex.neg_im,Complex.one_im,neg_zero] at hVi
    linarith
  unfold stripTan
  change 0<(stripCayley v).re ∧ (stripCayley v).im=0
  rw [stripCayley_re,stripCayley_im,hv]
  exact ⟨div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hV)),by norm_num⟩

theorem stripTan_continuousAt_real {t : ℝ} (ht : 0<t) (hT : t<2*Real.pi) : ContinuousAt stripTan (t:ℂ) := by
  have hE : Continuous (fun z : ℂ => periodicExp (z/2)) := Complex.continuous_exp.comp ((continuous_id.div_const 2).mul continuous_const)
  have hpos := (stripTan_real_positive ht hT).1
  have hn : 1+periodicExp ((t:ℂ)/2)≠0 := by
    intro h
    change 0<(Complex.I*((1-periodicExp ((t:ℂ)/2))/(1+periodicExp ((t:ℂ)/2)))).re at hpos
    rw [h,div_zero,mul_zero,Complex.zero_re] at hpos; linarith
  unfold stripTan stripCayley
  exact continuousAt_const.mul ((continuousAt_const.sub hE.continuousAt).div
    (continuousAt_const.add hE.continuousAt) hn)

theorem actual_toothQ_boundary_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ} (ht : toothGap n p t) :
    Tendsto (toothQ n hn p) (𝓝[actualToothDomain n p] (toothBoundaryMap n p t)) (𝓝 0) := by
  have h := actualToothInverse_boundary_limit hn p ht
  have H := (stripTan_continuousAt_real ht.1 ht.2.1).tendsto.comp h
  have hpos := stripTan_real_positive ht.1 ht.2.1
  have harg := (Complex.continuousAt_arg (Or.inl hpos.1)).tendsto.comp H
  rw [Complex.arg_eq_zero_iff.mpr ⟨hpos.1.le,hpos.2⟩] at harg
  unfold toothQ toothQLog
  simp only [Complex.log_im]
  exact harg

theorem stripTan_period_flip (z : ℂ) : stripTan (z+((2*Real.pi:ℝ):ℂ))= -(stripTan z)⁻¹ := by
  have h : periodicExp ((z+((2*Real.pi:ℝ):ℂ))/2)= -periodicExp (z/2) := by
    unfold periodicExp
    rw [show (z+((2*Real.pi:ℝ):ℂ))/2*Complex.I=z/2*Complex.I+Real.pi*Complex.I by push_cast; ring,
        Complex.exp_add,Complex.exp_pi_mul_I]
    ring
  unfold stripTan stripCayley
  rw [h]
  let v := periodicExp (z/2)
  change Complex.I*((1- -v)/(1+ -v))= -(Complex.I*((1-v)/(1+v)))⁻¹
  simp [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,Complex.inv_I]
  ring

theorem arg_neg_inv_of_upper {z : ℂ} (hz : 0<z.im) : (-z⁻¹).arg=Real.pi-z.arg := by
  have hπ : z.arg<Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hi : z⁻¹.im<0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr (by
      intro h; rw [h,Complex.zero_im] at hz; linarith))
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,Complex.arg_inv,if_neg hπ.ne]
  ring

theorem actual_toothQ_period {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ} (hw : w∈actualToothDomain n p) :
    toothQ n hn p (w+(toothPeriod n p:ℂ))=Real.pi-toothQ n hn p w := by
  have h := actualToothInverse_period hn p hw 1
  simp only [Int.cast_one,one_mul] at h
  unfold toothQ toothQLog
  rw [Complex.log_im,Complex.log_im,h,stripTan_period_flip,arg_neg_inv_of_upper
    (stripTan_im_positive (actualToothInverse_right hn p hw).1)]
end R552
