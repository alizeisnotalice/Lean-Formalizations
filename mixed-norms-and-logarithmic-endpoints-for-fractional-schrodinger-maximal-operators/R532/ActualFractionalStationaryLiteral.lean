module
public import R532.ActualFractionalStarParameter

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFractionalStationaryMain (α s γ κ τ t r:ℝ):ℂ:=
  let N:=actualStarFrequency α t r
  let lam:=t*N^α
  Complex.exp (((-Real.pi/4+(1-α)*lam:ℝ):ℂ)*Complex.I)/
    (Real.sqrt (2*Real.pi*α*(1-α)*t):ℂ)*
    ((N^(1-s-α/2)/actualLogWeight γ κ τ N:ℝ):ℂ)

def actualFractionalStationaryNormalizer (α s γ κ τ t r:ℝ):ℂ:=
  actualFractionalDephase α (actualStarScale α t r)*
    ((actualStarScale α t r:ℂ)*(((actualStarFrequency α t r)^(s-1)*
      actualLogWeight γ κ τ (actualStarFrequency α t r):ℝ):ℂ)*(2*(Real.pi:ℂ)))

theorem actualFractionalStationary_sqrt_scale {α t r:ℝ}(hα:0<α)(ht:0<t)(hr:0<r):
    actualStarScale α t r=Real.sqrt t*(actualStarFrequency α t r)^(α/2):=by
  have hN:=actualStarFrequency_pos hα ht hr
  unfold actualStarScale
  rw [Real.sqrt_mul ht.le]
  congr 1
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN.le]
  congr 1
  ring

theorem actualFractionalStationary_scalar_factor {α t:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t):
    (2*Real.pi*Real.sqrt t)/(Real.sqrt (2*Real.pi*α*(1-α)*t))=
      Real.sqrt Real.pi/Real.sqrt (α*(1-α)/2):=by
  let a:=2*Real.pi*α*(1-α)*t
  let b:=α*(1-α)/2
  have ha:0<a:=by dsimp[a];positivity
  have hb:0<b:=by dsimp[b];positivity
  change (2*Real.pi*Real.sqrt t)/Real.sqrt a=Real.sqrt Real.pi/Real.sqrt b
  apply (sq_eq_sq₀ (by positivity) (by positivity)).1
  rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt ha.le,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt hb.le]
  dsimp[a,b]
  field_simp [hα.ne',(sub_pos.mpr hα1).ne',ht.ne',Real.pi_ne_zero] <;> ring

theorem actualFractionalStationaryMain_normalized {α s t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r)
    (γ κ τ:ℝ):
    actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=
      (Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant:=by
  let N:=actualStarFrequency α t r
  let lam:=t*N^α
  let L:=actualStarScale α t r
  let W:=actualLogWeight γ κ τ N
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  have hW:0<W:=actualLogWeight_pos γ κ τ N
  have hLam:0<lam:=mul_pos ht (Real.rpow_pos_of_pos hN _)
  have hL:L^2=lam:=Real.sq_sqrt hLam.le
  have hL':L=Real.sqrt t*N^(α/2):=actualFractionalStationary_sqrt_scale hα ht hr
  have hP:N^(α/2)*N^(s-1)*N^(1-s-α/2)=1:=by
    rw [←Real.rpow_add hN,←Real.rpow_add hN,show α/2+(s-1)+(1-s-α/2)=0 by ring,Real.rpow_zero]
  have hAmp:L*(N^(s-1)*W)*(2*Real.pi)*(N^(1-s-α/2)/W)/Real.sqrt (2*Real.pi*α*(1-α)*t)=
      Real.sqrt Real.pi/Real.sqrt (α*(1-α)/2):=by
    rw [hL']
    calc
      _ =(2*Real.pi*Real.sqrt t)/(Real.sqrt (2*Real.pi*α*(1-α)*t))*(N^(α/2)*N^(s-1)*N^(1-s-α/2)):=by field_simp [hW.ne'] <;> ring
      _ = _:=by rw [hP,mul_one,actualFractionalStationary_scalar_factor hα hα1 ht]
  have hPhase:actualFractionalDephase α L*Complex.exp (((-Real.pi/4+(1-α)*lam:ℝ):ℂ)*Complex.I)=
      Complex.exp (-(Real.pi:ℂ)/4*Complex.I):=by
    unfold actualFractionalDephase
    rw [←Complex.exp_add]
    congr 1
    push_cast
    rw [←Complex.ofReal_pow,show L^2=lam from hL]
    ring
  unfold actualFractionalStationaryNormalizer actualFractionalStationaryMain actualFresnelConstant
  change actualFractionalDephase α L*((L:ℂ)*((N^(s-1)*W:ℝ):ℂ)*(2*(Real.pi:ℂ)))*
    (Complex.exp (((-Real.pi/4+(1-α)*lam:ℝ):ℂ)*Complex.I)/(Real.sqrt (2*Real.pi*α*(1-α)*t):ℂ)*
      ((N^(1-s-α/2)/W:ℝ):ℂ))=_
  calc
    _ = (actualFractionalDephase α L*Complex.exp (((-Real.pi/4+(1-α)*lam:ℝ):ℂ)*Complex.I))*
      ((L*(N^(s-1)*W)*(2*Real.pi)*(N^(1-s-α/2)/W)/Real.sqrt (2*Real.pi*α*(1-α)*t):ℝ):ℂ):=by
      push_cast
      ring
    _ = _:=by rw [hPhase,hAmp,Complex.ofReal_div];ring

/-- Literal leading term ratio in the original paper, for all fixed
admissible α,s,t and all three fixed real logarithmic exponents. -/
theorem actual_fractional_stationary_literal {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (ht:0<t)(ht1:t≤1)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>actualFractionalKernel α s γ κ τ t r/
      actualFractionalStationaryMain α s γ κ τ t r) (𝓝[>] 0) (𝓝 1):=by
  let B:ℂ:=(Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant
  have hB:B≠0:=by
    apply mul_ne_zero
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    · unfold actualFresnelConstant
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have H:Tendsto (fun r:ℝ=>actualFractionalStationaryNormalizer α s γ κ τ t r*
      actualFractionalKernel α s γ κ τ t r) (𝓝[>] 0) (𝓝 B):=by
    have H':=actual_fractional_physical_stationary hα hα1 hs hs1 ht ht1 γ κ τ
    apply H'.congr'
    apply Eventually.of_forall
    intro r
    unfold actualFractionalStationaryNormalizer
    ring
  have H':=H.div_const B
  rw [div_self hB] at H'
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0:0<r:=hr
  have hCross:=actualFractionalStationaryMain_normalized (s:=s) hα hα1 ht hr0 γ κ τ
  change actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=B at hCross
  rw [←hCross]
  have hA:actualFractionalStationaryNormalizer α s γ κ τ t r≠0:=by
    intro he
    rw [he,zero_mul] at hCross
    exact hB hCross.symm
  field_simp [hA]

end
end R532
