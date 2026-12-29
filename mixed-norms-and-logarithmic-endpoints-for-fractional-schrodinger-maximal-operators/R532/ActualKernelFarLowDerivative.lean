module
public import R532.ActualKernelFarCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFarLowWave (α s γ κ τ t x:ℝ):ℂ:=
  (actualFarLow s γ κ τ x:ℂ)*actualPhaseExp (fun y=>t*y^α) x

def actualFarLowWaveD (α s γ κ τ t x:ℝ):ℂ:=
  (((deriv (actualFarLow s γ κ τ) x:ℝ):ℂ)+
    ((t*α*x^(α-1)*actualFarLow s γ κ τ x:ℝ):ℂ)*Complex.I)*
      actualPhaseExp (fun y=>t*y^α) x

def actualFarLowWaveDD (α s γ κ τ t x:ℝ):ℂ:=
  (((deriv (deriv (actualFarLow s γ κ τ)) x:ℝ):ℂ)+
    ((2*t*α*x^(α-1)*deriv (actualFarLow s γ κ τ) x+
      t*α*(α-1)*x^(α-2)*actualFarLow s γ κ τ x:ℝ):ℂ)*Complex.I-
    (((t*α*x^(α-1))^2*actualFarLow s γ κ τ x:ℝ):ℂ))*
      actualPhaseExp (fun y=>t*y^α) x

theorem actualFarLowWave_continuous {α:ℝ}(hα:0<α)(s γ κ τ t:ℝ):
    Continuous (actualFarLowWave α s γ κ τ t):=by
  unfold actualFarLowWave actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualFarLow_smooth s γ κ τ).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le))).mul continuous_const))

theorem actualFarLowWaveD_continuousOn (α s γ κ τ t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (actualFarLowWaveD α s γ κ τ t) (Icc a b):=by
  unfold actualFarLowWaveD
  have hw:ContinuousOn (actualFarLow s γ κ τ) (Icc a b):=(actualFarLow_smooth s γ κ τ).continuous.continuousOn
  have hd:ContinuousOn (deriv (actualFarLow s γ κ τ)) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (actualFarLow_smooth s γ κ τ)).2.continuous.continuousOn
  exact ((Complex.continuous_ofReal.comp_continuousOn hd).add
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
      (actualRpow_continuousOn_positive ha _)).mul hw)).mul continuousOn_const)).mul
      (actualPhaseExp_continuousOn (continuousOn_const.mul (actualRpow_continuousOn_positive ha _)))

theorem actualFarLowWave_hasDeriv (α s γ κ τ t:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (actualFarLowWave α s γ κ τ t) (actualFarLowWaveD α s γ κ τ t x) x:=by
  let w:=actualFarLow s γ κ τ
  let p:=fun y:ℝ=>t*y^α
  have hw:=((actualFarLow_smooth s γ κ τ).differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hp:HasDerivAt p (t*α*x^(α-1)) x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.ne')).const_mul t using 1
    ring
  have H:=hw.mul (actualPhaseExp_hasDeriv hp)
  convert H using 1
  · funext y;rfl
  · unfold actualFarLowWaveD
    change _=((deriv w x:ℝ):ℂ)*actualPhaseExp p x+
      (w x:ℂ)*(((t*α*x^(α-1):ℝ):ℂ)*Complex.I*actualPhaseExp p x)
    push_cast
    ring

theorem actualFarLowWaveD_hasDeriv (α s γ κ τ t:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (actualFarLowWaveD α s γ κ τ t) (actualFarLowWaveDD α s γ κ τ t x) x:=by
  let w:=actualFarLow s γ κ τ
  let p:=fun y:ℝ=>t*y^α
  let u:=fun y:ℝ=>t*α*y^(α-1)
  let du:=t*α*(α-1)*x^(α-2)
  have hw:HasDerivAt w (deriv w x) x:=((actualFarLow_smooth s γ κ τ).differentiable (by simp) x).hasDerivAt
  have hd:HasDerivAt (deriv w) (deriv (deriv w) x) x:=
    (((contDiff_infty_iff_deriv.mp (actualFarLow_smooth s γ κ τ)).2).differentiable (by simp) x).hasDerivAt
  have hp:HasDerivAt p (u x) x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.ne')).const_mul t using 1
    unfold u;ring
  have hu:HasDerivAt u du x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hx.ne')).const_mul (t*α) using 1
    unfold du;rw [show α-1-1=α-2 by ring,mul_assoc]
  have H:= (hd.ofReal_comp.add ((hu.mul hw).ofReal_comp.mul_const Complex.I)).mul (actualPhaseExp_hasDeriv hp)
  rw [show actualFarLowWaveD α s γ κ τ t =
    (fun y=>((deriv w y:ℝ):ℂ)+((u y*w y:ℝ):ℂ)*Complex.I)*actualPhaseExp p from rfl]
  convert H using 1
  unfold actualFarLowWaveDD
  dsimp only [Pi.add_apply,Pi.mul_apply,u,du,w,p]
  push_cast
  linear_combination -((t:ℂ)*(α:ℂ)*((x^(α-1):ℝ):ℂ))^2*(actualFarLow s γ κ τ x:ℂ)*actualPhaseExp (fun y=>t*y^α) x * Complex.I_mul_I

end
end R532
