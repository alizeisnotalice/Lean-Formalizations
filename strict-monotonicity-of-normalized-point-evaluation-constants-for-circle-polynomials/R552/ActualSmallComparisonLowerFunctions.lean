module
public import R552.ActualSmallMiddleChord
public import R552.ActualSmallTanh
public import R552.ActualSmallMiddleNumerics
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

def smallMiddleLowerG (n:ℕ) (η:ℝ) : ℝ :=
  if n=2 then Real.sinh (Real.pi*η/2)/(Real.cosh (Real.pi*η/2)+Real.sqrt 2/2)
  else smallTanh (Real.pi*η/(n+2:ℝ))
def smallMiddleLowerA (n:ℕ) : ℝ := if n=2 then (2/(1708/1000))*(Real.pi/4) else Real.pi/(n+2:ℝ)
def smallMiddleLowerB (n:ℕ) : ℝ := if n=2 then (2/(1708/1000))*(1/3+172/1000)*(Real.pi/4)^3 else (Real.pi/(n+2:ℝ))^3/3

theorem smallMiddleSqrt2_bounds : (707/1000:ℝ)≤Real.sqrt 2/2 ∧ Real.sqrt 2/2≤708/1000 := by
  have h := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
  have h0 := Real.sqrt_nonneg 2
  constructor
  · by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (show 0≤(707/1000:ℝ)+Real.sqrt 2/2 by positivity)]
  · by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (show 0≤(708/1000:ℝ)+Real.sqrt 2/2 by positivity)]

theorem smallMiddleD3_fraction_deriv {c:ℝ} (hc:0≤c) (y:ℝ) :
    HasDerivAt (fun y=>Real.sinh y/(Real.cosh y+c)) ((1+c*Real.cosh y)/(Real.cosh y+c)^2) y := by
  convert (Real.hasDerivAt_sinh y).div ((Real.hasDerivAt_cosh y).add_const c)
    (by positivity [Real.cosh_pos y] : Real.cosh y+c≠0) using 1
  have h := Real.cosh_sq_sub_sinh_sq y
  field_simp [show Real.cosh y+c≠0 by positivity [Real.cosh_pos y]]
  nlinarith

theorem smallMiddleD3_fraction_mono {c:ℝ} (hc:0≤c) :
    Monotone (fun y=>Real.sinh y/(Real.cosh y+c)) := by
  apply monotone_of_deriv_nonneg
  · exact fun y=>(smallMiddleD3_fraction_deriv hc y).differentiableAt
  · intro y; rw [(smallMiddleD3_fraction_deriv hc y).deriv]; positivity [Real.cosh_pos y]

theorem smallMiddleLowerG_le_U {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2)
    {η:ℝ} (hη:0<η) : smallMiddleLowerG n η≤actualComparisonU (actualComparisonChannel n (by omega) p (actual_middle_node n).val η) := by
  let z:=actualComparisonChannel n (by omega) p (actual_middle_node n).val η
  have hy := smallMiddleChannel_height hn p hp hη
  have h0 := (mul_pos (smallForwardSlope_pos n p) hη).trans_le hy
  have hS := (smallForwardSlope_range n p hp).1
  have hY := (mul_le_mul_of_nonneg_right hS hη.le).trans hy
  unfold smallMiddleLowerG
  rw [show actualComparisonU (actualComparisonChannel n (by omega) p (actual_middle_node n).val η)=Real.sinh z.im/(Real.cosh z.im-Real.cos z.re) from actualComparisonU_formula h0]
  by_cases he:n=2
  · rw [if_pos he]
    have hN : (n:ℝ)=2 := by exact_mod_cast he
    rw [hN] at hY hS
    norm_num at hY
    have hY' : Real.pi*η/2≤z.im := by nlinarith
    have hx := smallMiddleChannel_horizontal hn p hp hη
    have hj : ((n+1:ℝ)/2-smallMiddleX n)=1/2 := by rw [he]; norm_num [smallMiddleX,actual_middle_node]
    have hx1 : z.re≤3*Real.pi/4 := by
      have hl : Real.pi/2≤smallForwardSlope n p := by norm_num at hS; linarith
      rw [hj] at hx
      linarith [hx.2]
    have hjn:=actualComparisonMiddle_index (by omega : 0<n)
    have hzR:0<z.re := by
      exact (actualComparisonChannel_realRange (by omega) p hjn.1 hjn.2 hη).1
    have hC := Real.cos_le_cos_of_nonneg_of_le_pi hzR.le (by linarith [Real.pi_pos] : 3*Real.pi/4≤Real.pi) hx1
    have hE:Real.cos (3*Real.pi/4)= -(Real.sqrt 2/2) := by rw [show 3*Real.pi/4=Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four]
    rw [hE] at hC
    exact (smallMiddleD3_fraction_mono (show 0≤Real.sqrt 2/2 by positivity) hY').trans
      (div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr h0.le) (comparisonChord_denom_pos h0) (by linarith))
  · rw [if_neg he]
    have hY' : Real.pi*η/(n+2:ℝ)≤z.im/2 := by
      linarith [show 2*Real.pi/(n+2:ℝ)*η=2*(Real.pi*η/(n+2:ℝ)) by ring]
    calc _≤smallTanh (z.im/2) := smallTanh_mono hY'
      _=Real.sinh z.im/(Real.cosh z.im+1) := (smallTanh_half_formula _).symm
      _≤_ := div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.mpr h0.le) (comparisonChord_denom_pos h0) (by linarith [Real.neg_one_le_cos z.re])

theorem smallMiddleD3_cubic {t:ℝ} (ht:0≤t) :
    (2/(1708/1000):ℝ)*(t-(1/3+172/1000)*t^3)≤
      Real.sinh (2*t)/(Real.cosh (2*t)+Real.sqrt 2/2) := by
  let c:=Real.sqrt 2/2
  let u:=smallTanh t
  have hc:0≤c := by positivity
  have hc' : c≤1 := smallMiddleSqrt2_bounds.2.trans (by norm_num)
  have hU:=smallTanh_range ht
  have hT:=smallTanh_cubic ht
  have hV:0≤(1-c)/(1+c) := by positivity
  have hV' : (1-c)/(1+c)≤(172/1000:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hc1 : (707/1000:ℝ)≤c := smallMiddleSqrt2_bounds.1
    linarith
  have he : Real.sinh (2*t)/(Real.cosh (2*t)+c)=
      (2/(1+c))* (u/(1+((1-c)/(1+c))*u^2)) := by
    rw [Real.sinh_two_mul,Real.cosh_two_mul]
    unfold u smallTanh
    have hcs:=Real.cosh_sq_sub_sinh_sq t
    have hch:=Real.cosh_pos t
    field_simp [hch.ne',show 1+c≠0 by positivity,
      show Real.cosh t^2+Real.sinh t^2+c≠0 by positivity]
    nlinarith [congrArg (fun s:ℝ=>s*Real.sinh t) hcs]
  rw [he]
  have hN : 0≤u/(1+((1-c)/(1+c))*u^2) := by positivity [hU.1]
  by_cases hP:t-(1/3+172/1000)*t^3≤0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hP).trans (mul_nonneg (by positivity) hN)
  · have hP' : 0≤t-(1/3+172/1000)*t^3 := by linarith
    have h1 : u-((1-c)/(1+c))*u^3≤u/(1+((1-c)/(1+c))*u^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg ((1-c)/(1+c))) (pow_nonneg hU.1 5)]
    have h2 : u^3≤t^3 := pow_le_pow_left₀ hU.1 hT.2 _
    have h3 := mul_le_mul hV' h2 (pow_nonneg hU.1 3) (by norm_num : 0≤(172/1000:ℝ))
    have h4 : t-(1/3+172/1000)*t^3≤u-((1-c)/(1+c))*u^3 := by linarith [hT.1]
    have h5 : (2/(1708/1000):ℝ)≤2/(1+c) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by have hc1 : c≤708/1000 := smallMiddleSqrt2_bounds.2; linarith)
    exact mul_le_mul h5 (h4.trans h1) hP' (by positivity)

theorem smallMiddleLowerG_cubic (n:ℕ) {η:ℝ} (hη:0≤η) :
    smallMiddleLowerA n*η-smallMiddleLowerB n*η^3≤smallMiddleLowerG n η := by
  unfold smallMiddleLowerA smallMiddleLowerB smallMiddleLowerG
  by_cases he:n=2
  · simp only [he,if_pos]
    have H:=smallMiddleD3_cubic (t:=Real.pi*η/4) (by positivity)
    convert H using 1 <;> ring_nf
  · simp only [if_neg he]
    have H:=(smallTanh_cubic (x:=Real.pi*η/(n+2:ℝ)) (by positivity)).1
    convert H using 1 <;> ring

end R552
