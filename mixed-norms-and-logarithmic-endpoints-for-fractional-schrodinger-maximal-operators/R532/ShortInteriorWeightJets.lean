module
public import R532.ShortInteriorHighUpper
public import R532.Gliding.AmplitudeDeriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorWeightSlope (s γ x:ℝ):ℝ:= -s*(x^2/(1+x^2))-γ*shortInteriorLogSlope x

theorem shortInteriorWeight_smooth (s γ:ℝ):ContDiff ℝ ∞ (shortInteriorWeight s γ):=by
  unfold shortInteriorWeight
  exact (actualJapanese_smooth.rpow_const_of_ne (fun x=>by positivity [actualJapanese_ge_one x])).mul
    ((actualLogLevel_smooth 1).rpow_const_of_ne (fun x=>(actualLogLevel_pos 1 x).ne'))

theorem shortInteriorWeightSlope_smooth (s γ:ℝ):ContDiff ℝ ∞ (shortInteriorWeightSlope s γ):=by
  unfold shortInteriorWeightSlope
  exact (contDiff_const.mul ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) (fun x=>by positivity))).sub
    (contDiff_const.mul shortInteriorLogSlope_smooth)

theorem shortInteriorWeight_deriv {x:ℝ}(hx:0<x)(s γ:ℝ):
    x*deriv (shortInteriorWeight s γ) x=shortInteriorWeight s γ x*shortInteriorWeightSlope s γ x:=by
  let J:=actualJapanese
  let L:=shortInteriorLog
  have hJ:0<J x:=by positivity [actualJapanese_ge_one x]
  have hL:0<L x:=shortInteriorLog_pos x
  have hDJ:=glideJapanese_derivative x
  have hDL:HasDerivAt L (deriv L x) x:=(shortInteriorLog_smooth.differentiable (by simp) x).hasDerivAt
  have H:=((hDJ.rpow_const (p:= -s) (Or.inl hJ.ne')).mul (hDL.rpow_const (p:= -γ) (Or.inl hL.ne'))).deriv
  change deriv (shortInteriorWeight s γ) x=_ at H
  rw [H]
  unfold shortInteriorWeightSlope shortInteriorLogSlope shortInteriorWeight
  change x*(x/J x*(-s)*J x^(-s-1)*L x^(-γ)+J x^(-s)*(deriv L x*(-γ)*L x^(-γ-1)))=
      J x^(-s)*L x^(-γ)*(-s*(x^2/(1+x^2))-γ*(x*deriv L x/L x))
  have h1:(J x)^(-s-1)=(J x)^(-s)/(J x):=by rw [Real.rpow_sub hJ,Real.rpow_one]
  have h2:(L x)^(-γ-1)=(L x)^(-γ)/(L x):=by rw [Real.rpow_sub hL,Real.rpow_one]
  rw [h1,h2]
  have h3:J x^2=1+x^2:=Real.sq_sqrt (by positivity)
  rw [←h3]
  field_simp [hJ.ne',hL.ne'] <;> ring

theorem shortInteriorWeight_deriv2 {x:ℝ}(hx:0<x)(s γ:ℝ):
    x^2*deriv (deriv (shortInteriorWeight s γ)) x=
      shortInteriorWeight s γ x*((shortInteriorWeightSlope s γ x)^2-shortInteriorWeightSlope s γ x+x*deriv (shortInteriorWeightSlope s γ) x):=by
  let f:=shortInteriorWeight s γ
  let sl:=shortInteriorWeightSlope s γ
  have hE:deriv f=ᶠ[𝓝 x] fun y=>f y*sl y/y:=(eventually_gt_nhds hx).mono (fun y hy=>by
    exact (eq_div_iff hy.ne').mpr (by rw [mul_comm];exact shortInteriorWeight_deriv hy s γ))
  rw [hE.deriv_eq]
  have hf:HasDerivAt f (deriv f x) x:=((shortInteriorWeight_smooth s γ).differentiable (by simp) x).hasDerivAt
  have hsl:HasDerivAt sl (deriv sl x) x:=((shortInteriorWeightSlope_smooth s γ).differentiable (by simp) x).hasDerivAt
  have HD:=((hf.mul hsl).div (hasDerivAt_id x) hx.ne').deriv
  change deriv (fun y=>f y*sl y/y) x=_ at HD
  rw [HD]
  change _=f x*(sl x^2-sl x+x*deriv sl x)
  have hF:deriv f x=f x*sl x/x:=hE.eq_of_nhds
  rw [hF]
  simp only [id_eq,Pi.mul_apply]
  field_simp <;> ring

theorem shortInteriorWeightSlope_bound {x:ℝ}(hx:0<x)(s γ:ℝ):
    |shortInteriorWeightSlope s γ x|≤|s|+|γ| ∧ x * |deriv (shortInteriorWeightSlope s γ) x|≤2*|s|+5*|γ|:=by
  let P:=fun x:ℝ=>x^2/(1+x^2)
  have hP:0≤P x ∧ P x≤1:=⟨by positivity,(div_le_one (by positivity)).2 (by linarith)⟩
  have hD:deriv P x=2*x/(1+x^2)^2:=by
    have H:=(((hasDerivAt_id x).pow 2).div (((hasDerivAt_id x).pow 2).const_add 1) (show 1+x^2≠0 by positivity)).deriv
    change deriv P x=_ at H
    rw [H]
    simp only [id_eq,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one]
    ring
  have hLog:=shortInteriorLogSlope_bounds hx
  have hLog1:=shortInteriorLogSlope_le_one hx
  constructor
  · unfold shortInteriorWeightSlope
    change |(-s)*P x-γ*shortInteriorLogSlope x|≤_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hP.1,abs_of_pos hLog.1]
    nlinarith [mul_le_mul_of_nonneg_left hP.2 (abs_nonneg s),mul_le_mul_of_nonneg_left hLog1 (abs_nonneg γ)]
  · have hPD:ContDiff ℝ ∞ P:= (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) (fun x=>by positivity)
    have H:=((((hPD.differentiable (by simp) x).hasDerivAt).const_mul (-s)).sub (((shortInteriorLogSlope_smooth.differentiable (by simp) x).hasDerivAt).const_mul γ)).deriv
    change deriv (shortInteriorWeightSlope s γ) x=_ at H
    rw [H,hD]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hx.le).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤2*x/(1+x^2)^2),mul_add]
    have hT:x*(2*x/(1+x^2)^2)≤2:=by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity:0<(1+x^2)^2)).2
      nlinarith [sq_nonneg (x^2)]
    have hU:=shortInteriorLogSlope_deriv_bound hx
    calc
      _=|s| * (x*(2*x/(1+x^2)^2))+|γ| * (x * |deriv shortInteriorLogSlope x|):=by ring
      _≤_:=by
        have hV: x * |deriv shortInteriorLogSlope x|≤5:=hU.trans (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hT (abs_nonneg s),mul_le_mul_of_nonneg_left hV (abs_nonneg γ)]

end
end R532
