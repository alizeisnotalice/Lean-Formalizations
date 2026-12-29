module
public import R532.ActualMovingPacket
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualCriticalLogSymbol (γ:ℝ)(x:ℝ):ℝ:=actualLogLevel 1 x^(-γ)

theorem actualCriticalLogSymbol_smooth (γ:ℝ):ContDiff ℝ ∞ (actualCriticalLogSymbol γ):=
  (actualLogLevel_smooth 1).rpow_const_of_ne (fun x=>(actualLogLevel_pos 1 x).ne')

theorem actualCriticalLogSymbol_even (γ x:ℝ):actualCriticalLogSymbol γ (-x)=actualCriticalLogSymbol γ x:=by
  unfold actualCriticalLogSymbol
  change (Real.log (Real.exp 1+actualJapanese (-x)))^(-γ)=_
  unfold actualJapanese
  rw [neg_sq]
  rfl

theorem actualCriticalLogSymbol_tendsto {γ:ℝ}(hγ:0<γ):Tendsto (actualCriticalLogSymbol γ) atTop (𝓝 0):=
  (tendsto_rpow_neg_atTop hγ).comp (actualLogLevel_atTop 1)

theorem actualCriticalLog_first (x:ℝ):
    deriv (actualLogLevel 1) x=x/(actualJapanese x*(Real.exp 1+actualJapanese x)):=by
  rw [show (1:ℕ)=0+1 by norm_num,actualLogLevel_succ_deriv]
  change (Real.exp 1+actualJapanese x)⁻¹*deriv actualJapanese x=_
  rw [(actualJapanese_hasDeriv x).deriv]
  have hJ:0<actualJapanese x:=zero_lt_one.trans_le (actualJapanese_ge_one x)
  field_simp [hJ.ne',show Real.exp 1+actualJapanese x≠0 by positivity] <;> ring

theorem actualCriticalLog_second (x:ℝ):
    deriv (deriv (actualLogLevel 1)) x=
    (Real.exp 1+(1-x^2)*actualJapanese x)/(actualJapanese x*(actualJapanese x*(Real.exp 1+actualJapanese x))^2):=by
  let J:=actualJapanese x
  have hJ:0<J:=zero_lt_one.trans_le (actualJapanese_ge_one x)
  have hH:0<J*(Real.exp 1+J):=by positivity
  have h1:HasDerivAt (fun y=>actualJapanese y*(Real.exp 1+actualJapanese y))
      ((x/J)*(Real.exp 1+J)+J*(x/J)) x:=by
    exact (actualJapanese_hasDeriv x).mul ((actualJapanese_hasDeriv x).const_add (Real.exp 1))
  have H:=(hasDerivAt_id x).div h1 hH.ne'
  rw [show deriv (actualLogLevel 1)=(fun y=>y/(actualJapanese y*(Real.exp 1+actualJapanese y))) by funext y;exact actualCriticalLog_first y]
  change deriv (id / fun y=>actualJapanese y*(Real.exp 1+actualJapanese y)) x=_
  rw [H.deriv]
  have hJ2:J^2=1+x^2:=by unfold J actualJapanese;rw [Real.sq_sqrt (by positivity)]
  change (1*(J*(Real.exp 1+J))-x*((x/J)*(Real.exp 1+J)+J*(x/J)))/(J*(Real.exp 1+J))^2=_
  change _=(Real.exp 1+(1-x^2)*J)/(J*(J*(Real.exp 1+J))^2)
  field_simp [hJ.ne',hH.ne',show Real.exp 1+J≠0 by positivity]
  linear_combination (Real.exp 1+J)*hJ2

theorem actualCriticalLog_concave_tail {x:ℝ}(hx:2≤x):
    deriv (deriv (actualLogLevel 1)) x≤0:=by
  rw [actualCriticalLog_second]
  have hJ:1≤actualJapanese x:=actualJapanese_ge_one x
  have hS:3≤x^2-1:=by nlinarith [sq_nonneg (x-2)]
  have hN:Real.exp 1+(1-x^2)*actualJapanese x≤0:=by
    have H:3≤(x^2-1)*actualJapanese x:=
      (mul_le_mul_of_nonneg_right hS (by linarith:0≤actualJapanese x)).trans' (by nlinarith)
    nlinarith [Real.exp_one_lt_d9, H]
  exact div_nonpos_of_nonpos_of_nonneg hN (by positivity)

theorem actualCriticalLogSymbol_first (γ x:ℝ):
    deriv (actualCriticalLogSymbol γ) x=
      (-γ)*actualLogLevel 1 x^(-γ-1)*deriv (actualLogLevel 1) x:=by
  unfold actualCriticalLogSymbol
  rw [(((actualLogLevel_smooth 1).differentiable (by norm_num) x).hasDerivAt.rpow_const (p:=(-γ))
    (Or.inl (actualLogLevel_pos 1 x).ne')).deriv]
  ring

theorem actualCriticalLogSymbol_second (γ x:ℝ):
    deriv (deriv (actualCriticalLogSymbol γ)) x=
      γ*(γ+1)*actualLogLevel 1 x^(-γ-2)*(deriv (actualLogLevel 1) x)^2-
        γ*actualLogLevel 1 x^(-γ-1)*deriv (deriv (actualLogLevel 1)) x:=by
  let L:=actualLogLevel 1
  have hL:0<L x:=actualLogLevel_pos 1 x
  have h1:HasDerivAt L (deriv L x) x:=((actualLogLevel_smooth 1).differentiable (by norm_num) x).hasDerivAt
  have hD:ContDiff ℝ ∞ (deriv L):= by simpa only [Function.iterate_one] using ContDiff.iterate_deriv 1 (actualLogLevel_smooth 1)
  have h2:HasDerivAt (deriv L) (deriv (deriv L) x) x:=(hD.differentiable (by norm_num) x).hasDerivAt
  have H:=(((h1.rpow_const (p:=(-γ-1)) (Or.inl hL.ne')).const_mul (-γ)).mul h2)
  rw [show deriv (actualCriticalLogSymbol γ)=fun y=> (-γ)*L y^(-γ-1)*deriv L y from funext (actualCriticalLogSymbol_first γ)]
  change deriv ((fun y=> -γ*L y^(-γ-1))*deriv L) x=_
  rw [H.deriv]
  change _=γ*(γ+1)*L x^(-γ-2)*(deriv L x)^2-γ*L x^(-γ-1)*deriv (deriv L) x
  rw [show -γ-1-1= -γ-2 by ring]
  ring

theorem actualCriticalLogSymbol_convex_tail {γ x:ℝ}(hγ:0≤γ)(hx:2≤x):
    0≤deriv (deriv (actualCriticalLogSymbol γ)) x:=by
  rw [actualCriticalLogSymbol_second]
  have hP:0<actualLogLevel 1 x:=actualLogLevel_pos 1 x
  have h₁:0≤γ*(γ+1)*actualLogLevel 1 x^(-γ-2)*(deriv (actualLogLevel 1) x)^2:=by positivity
  have h₂:γ*actualLogLevel 1 x^(-γ-1)*deriv (deriv (actualLogLevel 1)) x≤0:=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (actualCriticalLog_concave_tail hx)
  linarith

theorem actualCriticalLogSymbol_deriv_scaled_tendsto {γ:ℝ}(hγ:0<γ):
    Tendsto (fun x=>x*deriv (actualCriticalLogSymbol γ) x) atTop (𝓝 0):=by
  have hL:Tendsto (fun x=>γ*actualCriticalLogSymbol γ x) atTop (𝓝 0):=by
    simpa using (actualCriticalLogSymbol_tendsto hγ).const_mul γ
  apply squeeze_zero_norm' ?_ hL
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hJ:0<actualLogLevel 1 x:=actualLogLevel_pos 1 x
  rw [Real.norm_eq_abs,actualCriticalLogSymbol_first]
  have he:x*((-γ)*actualLogLevel 1 x^(-γ-1)*deriv (actualLogLevel 1) x)=
      (-γ)*actualCriticalLogSymbol γ x*(x*(deriv (actualLogLevel 1) x/actualLogLevel 1 x)):=by
    unfold actualCriticalLogSymbol
    rw [show -γ-1= -γ+(-1) by ring,Real.rpow_add hJ,Real.rpow_neg_one]
    ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos hγ,abs_of_nonneg (show 0≤actualCriticalLogSymbol γ x from Real.rpow_nonneg hJ.le _),abs_mul,abs_of_pos hx]
  have hB:=actualLogLevel_logderiv_bound 1 hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hx.le) (mul_nonneg hγ.le (Real.rpow_nonneg hJ.le _))).trans_eq ?_
  rw [show x*(1/x)=1 by field_simp [hx.ne'],mul_one]
  rfl

end
end R532
