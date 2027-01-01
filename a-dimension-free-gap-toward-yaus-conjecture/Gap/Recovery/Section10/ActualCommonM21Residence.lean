module
public import Gap.Recovery.Section10.ActualCommonM21NormalTraceUniform
public import Gap.Core.Comparison.LogTime
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving

def commonM21Gaussian (s v:ℝ):ℝ:=Real.exp (-((1/983040000:ℝ)*max 0 (logBandDistance (Real.log s) (Real.log s) (Real.log v)-Real.log 2)^2))

def commonM21Residence:ℝ:=Real.exp (2*(1/983040000:ℝ))*(20*(1+(52:ℝ)*Real.log 2))*(1+Real.log 2)*(1+2/(1/983040000:ℝ))/(1-Real.exp (-(1/983040000:ℝ)/2))

theorem commonM21Gaussian_pos(s v:ℝ):0<commonM21Gaussian s v:=Real.exp_pos _

theorem commonM21Gaussian_measurable(s:ℝ):Measurable (commonM21Gaussian s):=by
  unfold commonM21Gaussian logBandDistance
  fun_prop

theorem commonM21Residence_nonneg:0≤commonM21Residence:=by
  have hb:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  unfold commonM21Residence
  apply div_nonneg (by positivity)
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))

theorem commonM21_gaussian_dyadic {s v:ℝ}(hs:0<s)(hv:0<v)(z:ℤ)
    (hz:(2:ℝ)^z≤v/s∧v/s<(2:ℝ)^(z+1)):
    Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)≤commonM21Gaussian s v:=by
  have hJ₁ := (Real.log_le_log_iff (zpow_pos (by norm_num : (0:ℝ) < 2) z) (div_pos hv hs)).mpr hz.1
  have hJ₂ := (Real.log_lt_log_iff (div_pos hv hs) (zpow_pos (by norm_num : (0:ℝ) < 2) (z+1))).mpr hz.2
  rw [Real.log_zpow] at hJ₁ hJ₂
  simp only [Int.cast_add,Int.cast_one] at hJ₂
  rw [Real.log_div hv.ne' hs.ne'] at hJ₁ hJ₂
  let u:=Real.log v-Real.log s
  let b:=Real.log 2
  have hb:0≤b:=Real.log_nonneg (by norm_num)
  have habs:|u|≤|(z:ℝ)*b|+b:=by
    apply abs_le.mpr
    constructor
    · have h₀:=neg_le_abs ((z:ℝ)*b)
      dsimp only [u,b] at *
      linarith
    · have h₀:=le_abs_self ((z:ℝ)*b)
      dsimp only [u,b] at *
      linarith
  have hdist:logBandDistance (Real.log s) (Real.log s) (Real.log v)=|u|:=by
    unfold logBandDistance
    rw [show Real.log s-Real.log v= -u by unfold u;ring,show Real.log v-Real.log s=u from rfl,max_comm (-u) u,←abs_eq_max_neg]
    exact max_eq_right (abs_nonneg _)
  have hmax:max 0 (|u|-b)≤|(z:ℝ)*b|:=max_le (abs_nonneg _) (by linarith only [habs])
  have hsquare:=pow_le_pow_left₀ (le_max_left 0 (|u|-b)) hmax 2
  rw [sq_abs,mul_pow] at hsquare
  unfold commonM21Gaussian
  rw [hdist]
  apply Real.exp_le_exp.mpr
  dsimp only [b] at hsquare
  nlinarith only [hsquare,sq_nonneg (Real.log 2),sq_nonneg (z:ℝ)]

set_option maxHeartbeats 1000000 in
theorem commonM21_gaussian_residence {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
    {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
    (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s)(hT:0<T)(hTU:2*T≤Q.U)
    {x:Amb n}(hx:‖x‖=Real.sqrt n):
    (∫⁻t,ENNReal.ofReal (commonM21Gaussian s (Q.scale t x))∂logTime T)≤ENNReal.ofReal commonM21Residence:=by
  rw [logTime_formula hT]
  have he:=common_occupation Q hs (c₀:=1) (C₀:=1) (by norm_num) (le_refl 1) hT hTU
    (r:=1/983040000) (a:=Real.log 2) (by norm_num) (Real.log_nonneg (by norm_num)) hx
  simpa only [commonM21Gaussian,commonM21Residence,one_mul,div_self one_ne_zero,Real.log_one,add_zero] using he
end YauGap.Recovery
