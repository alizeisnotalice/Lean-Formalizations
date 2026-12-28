module
public import R552.ActualSmallForwardMiddleBounds
public import R552.ActualComparisonEnergyLimits
public import R552.ActualComparisonMiddleSector
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallMiddleX (n : ℕ) : ℝ := ((actual_middle_node n).val:ℝ)
def smallMiddleB (n : ℕ) (p : StrictExponent) : ℝ :=
  smallForwardScale n*smallForwardC n p/(1-Real.cos (smallForwardScale n*smallMiddleX n))
def smallMiddleθ (n : ℕ) (p : StrictExponent) : ℝ :=
  smallForwardSlope n p*((n+1:ℝ)/2-smallMiddleX n)*(1+smallMiddleB n p)

theorem smallMiddleX_bounds {n : ℕ} (hn : 2≤n) :
    (n+1:ℝ)/4≤smallMiddleX n ∧ smallMiddleX n≤(n+1:ℝ)/2 ∧
      (n+1:ℝ)/2-smallMiddleX n≤1/2 := by
  unfold smallMiddleX actual_middle_node
  simp only
  have h0 : 2*((n+1)/2)≤n+1 := by omega
  have h1 : n+1≤2*((n+1)/2)+1 := by omega
  have h2 : n+1≤4*((n+1)/2) := by omega
  have H0 : (2:ℝ)*(((n+1)/2:ℕ):ℝ)≤n+1 := by exact_mod_cast h0
  have H1 : (n+1:ℝ)≤2*(((n+1)/2:ℕ):ℝ)+1 := by exact_mod_cast h1
  have H2 : (n+1:ℝ)≤4*(((n+1)/2:ℕ):ℝ) := by exact_mod_cast h2
  exact ⟨by linarith,by linarith,by linarith⟩

theorem smallMiddle_angle_bounds {n : ℕ} (hn : 2≤n) :
    Real.pi/2≤smallForwardScale n*smallMiddleX n ∧ smallForwardScale n*smallMiddleX n≤Real.pi := by
  have h := smallMiddleX_bounds hn
  have H0 := mul_le_mul_of_nonneg_left h.1 (smallForwardScale_pos n).le
  have H1 := mul_le_mul_of_nonneg_left h.2.1 (smallForwardScale_pos n).le
  rw [smallForwardScale_half] at H1
  have H : smallForwardScale n*((n+1:ℝ)/4)=Real.pi/2 := by
    linarith [smallForwardScale_half n]
  rw [H] at H0
  exact ⟨H0,H1⟩

theorem smallMiddleB_nonnegative {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    0≤smallMiddleB n p := by
  have h := smallMiddle_angle_bounds hn
  have H := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/2 by positivity) h.2 h.1
  rw [Real.cos_pi_div_two] at H
  unfold smallMiddleB
  exact div_nonneg (mul_nonneg (smallForwardScale_pos n).le (smallForwardC_nonneg (by omega) p hp)) (by linarith)

theorem smallMiddleθ_nonnegative {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    0≤smallMiddleθ n p := by
  unfold smallMiddleθ
  exact mul_nonneg (mul_nonneg (smallForwardSlope_pos n p).le (sub_nonneg.mpr (smallMiddleX_bounds hn).2.1))
    (by linarith [smallMiddleB_nonnegative hn p hp])

theorem smallMiddleH_deriv_bound {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w.re∈Icc (smallMiddleX n) ((n+1:ℝ)/2)) :
    0≤(deriv (smallForwardFullH n (by omega) p) w).re ∧
      ‖deriv (smallForwardFullH n (by omega) p) w‖≤smallMiddleB n p := by
  have hr := smallMiddleX_bounds hn
  have H := smallForwardFullH_deriv_closed (by omega : 0<n) p hp (hr.1.trans hw.1) hw.2
  have hAng := smallMiddle_angle_bounds hn
  have hC := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [hAng.1,Real.pi_pos] : 0≤smallForwardScale n*smallMiddleX n)
    ((mul_le_mul_of_nonneg_left hw.2 (smallForwardScale_pos n).le).trans_eq (smallForwardScale_half n))
    (mul_le_mul_of_nonneg_left hw.1 (smallForwardScale_pos n).le)
  have hC0 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤Real.pi/2) hAng.2 hAng.1
  rw [Real.cos_pi_div_two] at hC0
  exact ⟨H.1,H.2.trans (div_le_div_of_nonneg_left (mul_nonneg (smallForwardScale_pos n).le
    (smallForwardC_nonneg (by omega) p hp)) (by linarith) (by linarith))⟩

theorem smallForwardF_channel_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : ℕ) (η : ℝ) :
    actualComparisonF n hn p ((j:ℂ)+(η:ℂ)*Complex.I)=actualComparisonChannel n hn p j η := by
  unfold actualComparisonF actualComparisonChannel actualUniformChannel
  congr 2
  push_cast
  ring

theorem smallForwardFullF_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {w : ℂ} (hw : w∈smallForwardStrip n) :
    HasDerivAt (smallForwardFullF n hn p)
      ((smallForwardSlope n p:ℝ)*(1+deriv (smallForwardFullH n hn p) w)) w := by
  let H := smallForwardFullH n hn p
  let lam := smallForwardSlope n p
  have hlam : (lam:ℂ)≠0 := by exact_mod_cast (smallForwardSlope_pos n p).ne'
  have hEq : smallForwardFullF n hn p=fun v=>(lam:ℝ)*(H v+v+((1/(p:ℝ)-1/2:ℝ):ℂ)) := by
    funext v
    unfold H smallForwardFullH
    change _=(lam:ℂ)*(smallForwardFullF n hn p v/(lam:ℂ)-v-((1/(p:ℝ)-1/2:ℝ):ℂ)+v+((1/(p:ℝ)-1/2:ℝ):ℂ))
    field_simp [hlam] <;> ring
  have HD := (((smallForwardFullH_analytic hn p hp w hw).differentiableAt.hasDerivAt.add (hasDerivAt_id w)).add_const
      ((1/(p:ℝ)-1/2:ℝ):ℂ)).const_mul (lam:ℂ)
  rw [hEq]
  convert HD using 1
  · funext v; simp only [Pi.add_apply,id_eq,H]
  · ring

theorem smallMiddleChannel_velocity {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {η : ℝ} (hη : 0<η) :
    actualChannelVelocity n (by omega) p (actual_middle_node n).val η=
      (smallForwardSlope n p:ℝ)*(1+deriv (smallForwardFullH n (by omega) p)
        ((smallMiddleX n:ℝ)+(η:ℂ)*Complex.I)) := by
  let hN : 0<n := by omega
  let j := (actual_middle_node n).val
  let w : ℂ := (j:ℂ)+(η:ℂ)*Complex.I
  have hj := actualComparisonMiddle_index hN
  have hR := smallMiddleX_bounds hn
  have hw : w∈smallForwardStrip n := by
    change 0<w.re ∧ w.re<(n+1:ℝ)
    have he : w.re=smallMiddleX n := by simp [w,smallMiddleX,j,Complex.add_re,Complex.mul_re]
    rw [he]
    exact ⟨(show 0<(n+1:ℝ)/4 by positivity).trans_le hR.1,hR.2.1.trans_lt (by linarith [show 0≤(n:ℝ) by positivity])⟩
  have hF := smallForwardFullF_derivative hN p hp hw
  have hlin : HasDerivAt (fun t:ℝ=>(j:ℂ)+(t:ℂ)*Complex.I) Complex.I η := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=η)).mul_const Complex.I).const_add (j:ℂ)
  have H := hF.hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt η hlin
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at H
  have hD : HasDerivAt (actualComparisonChannel n hN p j) (Complex.I*((smallForwardSlope n p:ℝ)*(1+deriv (smallForwardFullH n hN p) w))) η := by
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hη] with t ht
    change 0<t at ht
    change _=smallForwardFullF n hN p ((j:ℂ)+(t:ℂ)*Complex.I)
    rw [smallForwardFullF_upper_eq hN p (by simp [upperHalfPlane,Complex.add_im,Complex.mul_im,ht])]
    exact (smallForwardF_channel_eq hN p j t).symm
  exact mul_left_cancel₀ Complex.I_ne_zero ((actualComparisonChannel_derivative hN p hj.1 hj.2 hη).unique hD)

theorem smallMiddleChannel_height {n : ℕ} (hn : 2≤n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {η : ℝ} (hη : 0<η) :
    smallForwardSlope n p*η≤(actualComparisonChannel n (by omega) p (actual_middle_node n).val η).im := by
  let hN : 0<n := by omega
  let j := (actual_middle_node n).val
  let w : ℂ := (j:ℂ)+(η:ℂ)*Complex.I
  have hw : w∈upperHalfPlane := by simp [w,upperHalfPlane,Complex.add_im,Complex.mul_im,hη]
  have hR := smallMiddleX_bounds hn
  have hH := (smallForwardFullH_im_height hN p hp hR.1 hR.2.1 hη.le).1
  change 0≤(smallForwardFullH n hN p w).im at hH
  rw [smallForwardFullH_upper_eq hN p hw] at hH
  unfold smallForwardH at hH
  rw [Complex.sub_im,Complex.sub_im,Complex.div_ofReal_im,Complex.ofReal_im,sub_zero] at hH
  have hZ : w.im=η := by simp [w,Complex.add_im,Complex.mul_im]
  rw [hZ,smallForwardF_channel_eq hN p j η] at hH
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (smallForwardSlope_pos n p)).mp (by linarith : η≤_))

end R552
