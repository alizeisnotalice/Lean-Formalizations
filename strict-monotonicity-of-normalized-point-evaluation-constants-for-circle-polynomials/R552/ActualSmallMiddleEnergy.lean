module
public import R552.ActualSmallMiddleChord
public import R552.ActualSmallAnglePrimitive
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def smallMiddleZ (n:ℕ) (hn:0<n) (p:StrictExponent) (η:ℝ) := actualComparisonChannel n hn p (actual_middle_node n).val η
def smallMiddleU (n:ℕ) (hn:0<n) (p:StrictExponent) (η:ℝ) := actualComparisonU (smallMiddleZ n hn p η)
def smallMiddleW (n:ℕ) (hn:0<n) (p:StrictExponent) (η:ℝ) :=
  2*actualComparisonChord (smallMiddleZ n hn p η)*actualChannelVelocity n hn p (actual_middle_node n).val η

theorem smallMiddleU_deriv {n:ℕ} (hn:2≤n) (p:StrictExponent) {η:ℝ} (hη:0<η) :
    HasDerivAt (smallMiddleU n (by omega) p) (smallMiddleW n (by omega) p η).re η := by
  have hN:0<n := by omega
  have hj:=actualComparisonMiddle_index hN
  have hz:=actualComparisonChannel_upper hN p hj.1 hj.2 hη
  have h:=actualComparisonU_chain hz rfl (actualComparisonChannel_derivative hN p hj.1 hj.2 hη)
  convert h using 1
  · rfl
  unfold smallMiddleW smallMiddleZ
  norm_num [Complex.mul_re,Complex.mul_im]
  <;> ring

theorem smallMiddleE_deriv_inequality {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2)
    {η:ℝ} (hη:0<η) :
    (1+smallMiddleB n p)*(1-uniformHeightR (p:ℝ) η)*(smallMiddleW n (by omega) p η).re
      -smallMiddleB n p*‖smallMiddleW n (by omega) p η‖≤
      2*deriv (actualComparisonEnergyPath n (by omega) p (actual_middle_node n).val) η := by
  let hN:0<n := by omega
  let j:=(actual_middle_node n).val
  let H:=deriv (smallForwardFullH n hN p) ((smallMiddleX n:ℝ)+(η:ℂ)*Complex.I)
  let W:=smallMiddleW n hN p η
  let R:=uniformHeightR (p:ℝ) η
  let B:=smallMiddleB n p
  have hH := (smallMiddleH_deriv_bound hn p hp
    (w:=(smallMiddleX n:ℝ)+(η:ℂ)*Complex.I) (by
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact ⟨le_rfl,(smallMiddleX_bounds hn).2.1⟩)).2
  have hR:=actual_uniformHeightR_range (by linarith [p.2] : 0<(p:ℝ)) hη
  have hB:=smallMiddleB_nonnegative hn p hp
  have hj:=actualComparisonMiddle_index hN
  rw [(actualComparisonEnergyPath_derivative hN p hj.1 hj.2 hη).deriv]
  have hV:=smallMiddleChannel_velocity hn p hp hη
  have hL : actualComparisonLambda n p*smallForwardSlope n p=1 := by
    unfold actualComparisonLambda smallForwardSlope
    field_simp [Real.pi_ne_zero,(toothSlope_pos n p).ne',show (p:ℝ)≠0 by linarith [p.2]]
  have he : (actualComparisonLambda n p*R:ℝ)*actualChannelVelocity n hN p j η=(R:ℝ)*(1+H) := by
    rw [hV]
    have hEq : ((actualComparisonLambda n p*R:ℝ):ℂ)*(smallForwardSlope n p:ℝ)=(R:ℂ) := by
      norm_cast
      linear_combination R*hL
    rw [←mul_assoc,hEq]
  change (1+B)*(1-R)*W.re-B*‖W‖≤2*(actualComparisonChord (smallMiddleZ n hN p η)*actualChannelVelocity n hN p j η*(1-(actualComparisonLambda n p*R:ℝ)*actualChannelVelocity n hN p j η)).re
  rw [he]
  have hX : 2*(actualComparisonChord (smallMiddleZ n hN p η)*actualChannelVelocity n hN p j η*(1-(R:ℝ)*(1+H))).re=(1-R)*W.re-R*(W*H).re := by
    have hh : (2:ℂ)*(actualComparisonChord (smallMiddleZ n hN p η)*actualChannelVelocity n hN p j η*(1-(R:ℝ)*(1+H)))=(1-(R:ℂ))*W-(R:ℂ)*(W*H) := by unfold W smallMiddleW; ring
    have Hh:=congrArg Complex.re hh
    simpa [Complex.mul_re,Complex.mul_im,Complex.sub_re] using Hh
  rw [hX]
  have hWH : (W*H).re≤‖W‖*B := by
    calc _≤‖W*H‖ := Complex.re_le_norm _
      _=‖W‖*‖H‖ := norm_mul _ _
      _≤_ := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
  have hWR := Complex.re_le_norm W
  have hA:=mul_le_mul_of_nonneg_left hWH hR.1.le
  have hB' : 0≤B*(1-R) := mul_nonneg hB (by linarith [hR.2])
  have hC:=mul_le_mul_of_nonneg_left hWR hB'
  nlinarith

theorem smallMiddleY_deriv {n:ℕ} (hn:2≤n) (p:StrictExponent) {η:ℝ} (hη:0<η) :
    HasDerivAt (fun η=>(smallMiddleZ n (by omega) p η).im)
      (actualChannelVelocity n (by omega) p (actual_middle_node n).val η).re η := by
  have hN:0<n := by omega
  have hj:=actualComparisonMiddle_index hN
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η (actualComparisonChannel_derivative hN p hj.1 hj.2 hη)
  convert h using 1
  · rfl
  simp [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,Complex.mul_im]

theorem smallMiddleW_norm_bound {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2)
    (hθ:smallMiddleθ n p<Real.pi/2) {η:ℝ} (hη:0<η) :
    ‖smallMiddleW n (by omega) p η‖≤Real.sqrt (1+smallMiddleB n p^2)*
      (actualChannelVelocity n (by omega) p (actual_middle_node n).val η).re/
      (Real.cosh (smallMiddleZ n (by omega) p η).im+Real.cos (smallMiddleθ n p)) := by
  let hN:0<n := by omega
  let j:=(actual_middle_node n).val
  let z:=smallMiddleZ n hN p η
  let H:=deriv (smallForwardFullH n hN p) ((smallMiddleX n:ℝ)+(η:ℂ)*Complex.I)
  let v:=actualChannelVelocity n hN p j η
  let B:=smallMiddleB n p
  let θ:=smallMiddleθ n p
  let lam:=smallForwardSlope n p
  have hH := smallMiddleH_deriv_bound hn p hp
    (w:=(smallMiddleX n:ℝ)+(η:ℂ)*Complex.I) (by
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
      exact ⟨le_rfl,(smallMiddleX_bounds hn).2.1⟩)
  have hV : v=(lam:ℝ)*(1+H) := smallMiddleChannel_velocity hn p hp hη
  have hVr:v.re=lam*(1+H.re) := by rw [hV]; simp [Complex.mul_re,Complex.add_re]
  have hVi:v.im=lam*H.im := by rw [hV]; simp [Complex.mul_im,Complex.add_im]
  have hL:=smallForwardSlope_pos n p
  have hVr0 : 0<v.re := by rw [hVr]; exact mul_pos hL (by linarith [hH.1])
  have hLrv : lam≤v.re := by rw [hVr]; nlinarith [mul_nonneg hL.le hH.1]
  have hB:=smallMiddleB_nonnegative hn p hp
  have hHim : |H.im|≤B := (Complex.abs_im_le_norm H).trans hH.2
  have hvIm : |v.im|≤v.re*B := by rw [hVi,abs_mul,abs_of_pos hL]; exact mul_le_mul hLrv hHim (abs_nonneg _) hVr0.le
  have hv : ‖v‖≤Real.sqrt (1+B^2)*v.re := by
    have h := mul_self_le_mul_self (abs_nonneg _) hvIm
    have hh : v.im^2≤(v.re*B)^2 := by simpa only [←pow_two,sq_abs] using h
    have hs := Real.sq_sqrt (show 0≤1+B^2 by positivity)
    have hN := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply] at hN
    have hsq : ‖v‖^2≤(Real.sqrt (1+B^2)*v.re)^2 := by
      rw [mul_pow,hs]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hz0 : 0<z.im := actualComparisonChannel_upper hN p (actualComparisonMiddle_index hN).1 (actualComparisonMiddle_index hN).2 hη
  have hx:=smallMiddleChannel_horizontal hn p hp hη
  have hx1 : z.re≤Real.pi := hx.2.trans (by
    have H:=mul_nonneg hL.le (sub_nonneg.mpr (smallMiddleX_bounds hn).2.1)
    linarith)
  have hθ0:=smallMiddleθ_nonnegative hn p hp
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi-θ by linarith [Real.pi_pos]) hx1 hx.1
  rw [Real.cos_pi_sub] at hcos
  have hden:0<Real.cosh z.im+Real.cos θ := by
    have hh:=Real.cos_pos_of_mem_Ioo (show θ∈Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hθ⟩)
    positivity [Real.cosh_pos z.im]
  change ‖(2:ℂ)*actualComparisonChord z*v‖≤_
  rw [norm_mul,norm_mul,actualComparisonChord_norm hz0]
  norm_num
  calc _=‖v‖/(Real.cosh z.im-Real.cos z.re) := by ring
    _≤(Real.sqrt (1+B^2)*v.re)/(Real.cosh z.im-Real.cos z.re) :=
      div_le_div_of_nonneg_right hv (comparisonChord_denom_pos hz0).le
    _≤_ := div_le_div_of_nonneg_left (by positivity) hden (by linarith)

end R552
