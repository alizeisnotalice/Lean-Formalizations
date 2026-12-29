module
public import R532.ActualFractionalHighTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFullOscillation_plus_center {α s N lam:ℝ}(hα:0<α)(hα1:α<1)(hN:1≤N)(hlam:0<lam)
    (γ κ τ:ℝ):
    let D:=|s|+|γ|+|κ|+|τ|
    let M:=Real.exp (2*D)*(1+2*D)
    ‖∫y in 3/4..5/4,actualFullOscillation α 1 s γ κ τ N lam y‖≤4*M*(1+D)/(lam*α):=by
  let D:=|s|+|γ|+|κ|+|τ|
  let M:=Real.exp (2*D)*(1+2*D)
  let v:=actualBesselWeight s γ κ τ N
  let f:=fun y=>lam*actualFullFracPhase α 1 y
  let u:=fun y=>lam*actualFullFracSlope α 1 y
  let du:=fun y=>lam*actualFullFracCurvature α y
  have hD:0≤D:=by dsimp[D];positivity
  have hM:0≤M:=by dsimp[M];positivity
  have ha0:0<(3/4:ℝ):=by norm_num
  have hV:ContDiff ℝ 1 v:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have hF:ContinuousOn f (Icc (3/4:ℝ) (5/4)):=(continuous_const.mul (actualFullFracPhase_continuous hα 1)).continuousOn
  have hU:ContinuousOn u (Icc (3/4:ℝ) (5/4)):=continuousOn_const.mul (actualFullFracSlope_continuousOn α 1 ha0)
  have hDU:ContinuousOn du (Icc (3/4:ℝ) (5/4)):=continuousOn_const.mul (actualFullFracCurvature_continuousOn α ha0)
  have hB:∀y∈Icc (3/4:ℝ) (5/4),v y≤M:=by
    intro y hy
    have hx:y-1∈Icc (-1/4:ℝ) (1/4):=⟨by linarith [hy.1],by linarith [hy.2]⟩
    have H:=(actualWeightAmplitude_bounds s γ κ τ hN hx).1
    exact (le_abs_self _).trans H
  have hDer:∀y∈Icc (3/4:ℝ) (5/4),|deriv v y|≤2*M*D:=by
    intro y hy
    have hy0:0<y:=ha0.trans_le hy.1
    refine (actualBesselWeight_deriv_bound s γ κ τ (zero_lt_one.trans_le hN) hy0).trans ?_
    change v y*D/y≤_
    calc
      _ ≤ M*D/y:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB y hy) hD) hy0.le
      _ ≤ _ := (div_le_iff₀ hy0).2 (by nlinarith only [mul_nonneg (mul_nonneg hM hD) (show 0≤2*y-1 by linarith [hy.1])])
  have hL:∀y∈Icc (3/4:ℝ) (5/4),lam*α≤|u y|:=by
    intro y hy
    unfold u
    rw [abs_mul,abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (actualFullFracSlope_plus hα (ha0.trans_le hy.1)) hlam.le
  have hS:∀y∈Icc (3/4:ℝ) (5/4),du y≤0:=fun y hy=>
    mul_nonpos_of_nonneg_of_nonpos hlam.le (actualFullFracCurvature_nonpos hα hα1 (ha0.trans_le hy.1))
  have H:=actualOscillation_first_weighted (show (3/4:ℝ)≤5/4 by norm_num) (mul_pos hlam hα)
    f u du hF hU hDU
    (fun y hy=>(actualFullFracPhase_hasDeriv α 1 (ha0.trans_le hy.1)).const_mul lam)
    (fun y hy=>(actualFullFracSlope_hasDeriv α 1 (ha0.trans_le hy.1)).const_mul lam)
    hL (Or.inr hS) (fun y=>(v y:ℂ)) (fun y=>((deriv v y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hV.continuous_deriv_one.continuousOn)
    (fun y _=>(hV.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  simp only [Complex.norm_real,Real.norm_eq_abs] at H
  rw [abs_of_pos (show 0<v (5/4) from actualBesselWeight_pos s γ κ τ N (5/4))] at H
  have hI:(∫y in (3/4:ℝ)..5/4,|deriv v y|)≤M*D:=by
    calc
      _ ≤ ∫y in (3/4:ℝ)..5/4,2*M*D:=intervalIntegral.integral_mono_on (by norm_num)
        (hV.continuous_deriv_one.abs.intervalIntegrable _ _) intervalIntegrable_const hDer
      _ = _:=by rw [intervalIntegral.integral_const];norm_num [smul_eq_mul];ring
  change ‖∫y in 3/4..5/4,(v y:ℂ)*actualPhaseExp f y‖≤_
  refine H.trans ?_
  calc
    _ ≤ (4/(lam*α))*(M+M*D):=mul_le_mul_of_nonneg_left
      (add_le_add (hB _ (by norm_num)) hI) (by positivity)
    _ = _:=by change _=4*M*(1+D)/(lam*α);ring

-- The actual phase multiplier must be inside the complex exponential.
theorem actualFullOscillation_center_dephase (α s γ κ τ N L:ℝ):
    Complex.exp (((-(L^2*(1-α)):ℝ):ℂ)*Complex.I)*
      (∫y in 3/4..5/4,actualFullOscillation α (-1) s γ κ τ N (L^2) y)=
      ∫x in -1/4..1/4,(actualWeightAmplitude s γ κ τ N x:ℂ)*
        actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x:=by
  have H: (∫y in 3/4..5/4,actualFullOscillation α (-1) s γ κ τ N (L^2) y)=
      ∫x in -1/4..1/4,actualFullOscillation α (-1) s γ κ τ N (L^2) (x+1):=by
    rw [intervalIntegral.integral_comp_add_right]
    norm_num
  rw [H,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  unfold actualFullOscillation actualBesselWeight actualPhaseExp actualFullFracPhase actualFractionalStationaryRaw
  have he:x+1-1=x:=by ring
  dsimp only
  rw [he]
  rw [←mul_assoc,mul_comm (Complex.exp _),mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  rw [add_comm x 1]
  ring

end
end R532
