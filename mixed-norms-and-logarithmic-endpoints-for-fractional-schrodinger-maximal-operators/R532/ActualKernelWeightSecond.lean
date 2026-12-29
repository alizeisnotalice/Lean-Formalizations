module
public import R532.ActualKernelNearEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualLevelLogSlope (j:ℕ)(x:ℝ):ℝ:=deriv (actualLogLevel j) x/actualLogLevel j x

theorem actualLevelLogSlope_zero (x:ℝ):
    actualLevelLogSlope 0 x=x/(1+x^2):=by
  unfold actualLevelLogSlope
  change deriv actualJapanese x/actualJapanese x=_
  rw [(actualJapanese_hasDeriv x).deriv,div_div]
  have H:actualJapanese x*actualJapanese x=1+x^2:=by
    unfold actualJapanese;exact Real.mul_self_sqrt (by positivity)
  rw [H]

theorem actualLevelLogSlope_zero_hasDeriv (x:ℝ):
    HasDerivAt (actualLevelLogSlope 0) ((1-x^2)/(1+x^2)^2) x:=by
  have H:HasDerivAt (fun y:ℝ=>y/(1+y^2)) ((1*(1+x^2)-x*(2*x))/(1+x^2)^2) x:=by
    have hD:HasDerivAt (fun y:ℝ=>1+y^2) (2*x) x:=by
      simpa [mul_comm] using ((hasDerivAt_id x).pow 2).const_add 1
    exact (hasDerivAt_id x).div hD (by positivity)
  rw [show actualLevelLogSlope 0=(fun y=>y/(1+y^2)) from funext actualLevelLogSlope_zero]
  convert H using 1
  ring

theorem actualLevelLogSlope_zero_deriv_bound {x:ℝ}(hx:1≤x):
    |deriv (actualLevelLogSlope 0) x|≤2/x^2:=by
  have hDen:|(1+x^2)^2| = (1+x^2)^2:=abs_of_nonneg (sq_nonneg _)
  rw [(actualLevelLogSlope_zero_hasDeriv x).deriv,abs_div,hDen]
  have hx0:0<x:=zero_lt_one.trans_le hx
  have hBound:|1-x^2|≤1+x^2:=by
    have h:=abs_add_le (1:ℝ) (-(x^2))
    rw [abs_one,abs_neg,abs_of_nonneg (sq_nonneg x),←sub_eq_add_neg] at h
    exact h
  calc
    _ ≤ (1+x^2)/(1+x^2)^2:=div_le_div_of_nonneg_right hBound (sq_nonneg _)
    _ = 1/(1+x^2):=by field_simp
    _ ≤ 2/x^2:=by
      apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx0)).2
      nlinarith

def actualLevelLogFactor (j:ℕ)(x:ℝ):ℝ:=
  actualLogLevel j x/(Real.exp 1+actualLogLevel j x)/actualLogLevel (j+1) x

theorem actualLevelLogSlope_succ (j:ℕ)(x:ℝ):
    actualLevelLogSlope (j+1) x=actualLevelLogFactor j x*actualLevelLogSlope j x:=by
  unfold actualLevelLogSlope actualLevelLogFactor
  rw [actualLogLevel_succ_deriv]
  field_simp [(actualLogLevel_pos j x).ne'] <;> ring

theorem actualLevelLogFactor_range (j:ℕ)(x:ℝ):0≤actualLevelLogFactor j x∧actualLevelLogFactor j x≤1:=by
  unfold actualLevelLogFactor
  have hJ:=actualLogLevel_pos j x
  have hK:=actualLogLevel_pos (j+1) x
  have hE:0<Real.exp 1+actualLogLevel j x:=add_pos (Real.exp_pos _) hJ
  refine ⟨by positivity,?_⟩
  apply (div_le_one hK).2
  exact ((div_le_one hE).2 (by linarith [Real.exp_pos (1:ℝ)])).trans (actualLogLevel_ge_one _ _)

theorem actualLevelLogFactor_deriv_bound (j:ℕ){x:ℝ}(hx:1≤x):
    |deriv (actualLevelLogFactor j) x|≤2/x:=by
  let J:=actualLogLevel j
  let K:=actualLogLevel (j+1)
  let b:=Real.exp 1
  have hb:0<b:=Real.exp_pos _
  have hJ:0<J x:=actualLogLevel_pos j x
  have hK:0<K x:=actualLogLevel_pos (j+1) x
  have hE:0<b+J x:=add_pos hb hJ
  have hx0:0<x:=zero_lt_one.trans_le hx
  have dJ:HasDerivAt J (deriv J x) x:=((actualLogLevel_smooth j).differentiable (by simp) x).hasDerivAt
  have dK:HasDerivAt K (deriv K x) x:=((actualLogLevel_smooth (j+1)).differentiable (by simp) x).hasDerivAt
  have hF:HasDerivAt (fun y=>J y/(b+J y)) (b*deriv J x/(b+J x)^2) x:=by
    convert dJ.div (dJ.const_add b) hE.ne' using 1
    ring
  have hFD:HasDerivAt (actualLevelLogFactor j)
      ((b*J x/(b+J x)^2/K x)*(deriv J x/J x)-
        actualLevelLogFactor j x*(deriv K x/K x)) x:=by
    have HH:=hF.div dK hK.ne'
    convert HH using 1
    · funext y; rfl
    · unfold actualLevelLogFactor
      change (b*J x/(b+J x)^2/K x)*(deriv J x/J x)-(J x/(b+J x)/K x)*(deriv K x/K x)=
        ((b*deriv J x/(b+J x)^2)*K x-(J x/(b+J x))*deriv K x)/(K x)^2
      field_simp [hJ.ne',hK.ne',hE.ne'] <;> ring
  rw [hFD.deriv]
  have h1:0≤b*J x/(b+J x)^2/K x:=by positivity
  have h2:b*J x/(b+J x)^2/K x≤1:=by
    apply (div_le_one hK).2
    refine ((div_le_one (sq_pos_of_pos hE)).2 (by nlinarith [sq_nonneg b,sq_nonneg (J x),mul_nonneg hb.le hJ.le])).trans
      (actualLogLevel_ge_one _ _)
  have h3:=actualLevelLogFactor_range j x
  have h4:|deriv J x/J x|≤1/x:=actualLogLevel_logderiv_bound j hx0
  have h5:|deriv K x/K x|≤1/x:=actualLogLevel_logderiv_bound (j+1) hx0
  have hAbs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  calc
    _ ≤ |(b*J x/(b+J x)^2/K x)*(deriv J x/J x)|+
        |actualLevelLogFactor j x*(deriv K x/K x)|:=hAbs _ _
    _ ≤ 1*(1/x)+1*(1/x):=by
      rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h3.1]
      exact add_le_add (mul_le_mul h2 h4 (abs_nonneg _) zero_le_one)
        (mul_le_mul h3.2 h5 (abs_nonneg _) zero_le_one)
    _ = _:=by ring

theorem actualLevelLogSlope_smooth (j:ℕ):ContDiff ℝ ∞ (actualLevelLogSlope j):=by
  unfold actualLevelLogSlope
  exact (contDiff_infty_iff_deriv.mp (actualLogLevel_smooth j)).2.div (actualLogLevel_smooth j)
    (fun x=>(actualLogLevel_pos j x).ne')

theorem actualLevelLogFactor_smooth (j:ℕ):ContDiff ℝ ∞ (actualLevelLogFactor j):=by
  unfold actualLevelLogFactor
  exact ((actualLogLevel_smooth j).div (contDiff_const.add (actualLogLevel_smooth j))
    (fun x=>(add_pos (Real.exp_pos _) (actualLogLevel_pos j x)).ne')).div (actualLogLevel_smooth (j+1))
    (fun x=>(actualLogLevel_pos (j+1) x).ne')

/-- Actual second logarithmic derivative on the whole physical ray,
uniform through any finite number of iterated logarithms. -/
theorem actualLevelLogSlope_deriv_bound (j:ℕ){x:ℝ}(hx:1≤x):
    |deriv (actualLevelLogSlope j) x|≤(2+2*(j:ℝ))/x^2:=by
  have hx0:0<x:=zero_lt_one.trans_le hx
  induction j with
  | zero=>simpa using actualLevelLogSlope_zero_deriv_bound hx
  | succ j ih=>
    have HD:HasDerivAt (actualLevelLogSlope (j+1))
        (deriv (actualLevelLogFactor j) x*actualLevelLogSlope j x+
          actualLevelLogFactor j x*deriv (actualLevelLogSlope j) x) x:=by
      rw [show actualLevelLogSlope (j+1)=actualLevelLogFactor j*actualLevelLogSlope j by
        funext y;exact actualLevelLogSlope_succ j y]
      exact (((actualLevelLogFactor_smooth j).differentiable (by simp) x).hasDerivAt.mul
        ((actualLevelLogSlope_smooth j).differentiable (by simp) x).hasDerivAt)
    rw [HD.deriv]
    have hF:=actualLevelLogFactor_range j x
    have hS:|actualLevelLogSlope j x|≤1/x:=actualLogLevel_logderiv_bound j hx0
    have hD:=actualLevelLogFactor_deriv_bound j hx
    calc
      _ ≤ |deriv (actualLevelLogFactor j) x*actualLevelLogSlope j x|+
          |actualLevelLogFactor j x*deriv (actualLevelLogSlope j) x|:=abs_add_le _ _
      _ ≤ (2/x)*(1/x)+1*((2+2*(j:ℝ))/x^2):=by
        rw [abs_mul,abs_mul,abs_of_nonneg hF.1]
        exact add_le_add (mul_le_mul hD hS (abs_nonneg _) (by positivity))
          (mul_le_mul hF.2 ih (abs_nonneg _) zero_le_one)
      _ = _:=by push_cast;ring

end
end R532
