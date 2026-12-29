module
public import R532.Gliding.ShortTimeCompactDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def shortLowWave (α s γ N t x:ℝ):ℂ:=
  (shortScaledCutoffAmplitude false s γ N x:ℂ)*actualPhaseExp (fun y=>t*y^α) x

def shortLowWaveD (α s γ N t x:ℝ):ℂ:=
  (((deriv (shortScaledCutoffAmplitude false s γ N) x:ℝ):ℂ)+
    ((t*α*x^(α-1)*shortScaledCutoffAmplitude false s γ N x:ℝ):ℂ)*Complex.I)*
      actualPhaseExp (fun y=>t*y^α) x

def shortLowWaveDD (α s γ N t x:ℝ):ℂ:=
  (((deriv (deriv (shortScaledCutoffAmplitude false s γ N)) x:ℝ):ℂ)+
    ((2*t*α*x^(α-1)*deriv (shortScaledCutoffAmplitude false s γ N) x+
      t*α*(α-1)*x^(α-2)*shortScaledCutoffAmplitude false s γ N x:ℝ):ℂ)*Complex.I-
    (((t*α*x^(α-1))^2*shortScaledCutoffAmplitude false s γ N x:ℝ):ℂ))*
      actualPhaseExp (fun y=>t*y^α) x

theorem shortLowWave_continuous {α:ℝ}(hα:0<α)(s γ N t:ℝ):
    Continuous (shortLowWave α s γ N t):=by
  unfold shortLowWave actualPhaseExp
  exact (Complex.continuous_ofReal.comp (shortScaledCutoffAmplitude_smooth false s γ N).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.le))).mul continuous_const))

theorem shortLowWaveD_continuousOn (α s γ N t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (shortLowWaveD α s γ N t) (Icc a b):=by
  unfold shortLowWaveD
  have hw:ContinuousOn (shortScaledCutoffAmplitude false s γ N) (Icc a b):=(shortScaledCutoffAmplitude_smooth false s γ N).continuous.continuousOn
  have hd:ContinuousOn (deriv (shortScaledCutoffAmplitude false s γ N)) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (shortScaledCutoffAmplitude_smooth false s γ N)).2.continuous.continuousOn
  exact ((Complex.continuous_ofReal.comp_continuousOn hd).add
    ((Complex.continuous_ofReal.comp_continuousOn ((continuousOn_const.mul
      (actualRpow_continuousOn_positive ha _)).mul hw)).mul continuousOn_const)).mul
      (actualPhaseExp_continuousOn (continuousOn_const.mul (actualRpow_continuousOn_positive ha _)))

theorem shortLowWave_hasDeriv (α s γ N t:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (shortLowWave α s γ N t) (shortLowWaveD α s γ N t x) x:=by
  let w:=shortScaledCutoffAmplitude false s γ N
  let p:=fun y:ℝ=>t*y^α
  have hw:=((shortScaledCutoffAmplitude_smooth false s γ N).differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hp:HasDerivAt p (t*α*x^(α-1)) x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.ne')).const_mul t using 1
    ring
  have H:=hw.mul (actualPhaseExp_hasDeriv hp)
  convert H using 1
  · funext y;rfl
  · unfold shortLowWaveD
    change _=((deriv w x:ℝ):ℂ)*actualPhaseExp p x+
      (w x:ℂ)*(((t*α*x^(α-1):ℝ):ℂ)*Complex.I*actualPhaseExp p x)
    push_cast
    ring

theorem shortLowWaveD_hasDeriv (α s γ N t:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (shortLowWaveD α s γ N t) (shortLowWaveDD α s γ N t x) x:=by
  let w:=shortScaledCutoffAmplitude false s γ N
  let p:=fun y:ℝ=>t*y^α
  let u:=fun y:ℝ=>t*α*y^(α-1)
  let du:=t*α*(α-1)*x^(α-2)
  have hw:HasDerivAt w (deriv w x) x:=((shortScaledCutoffAmplitude_smooth false s γ N).differentiable (by simp) x).hasDerivAt
  have hd:HasDerivAt (deriv w) (deriv (deriv w) x) x:=
    (((contDiff_infty_iff_deriv.mp (shortScaledCutoffAmplitude_smooth false s γ N)).2).differentiable (by simp) x).hasDerivAt
  have hp:HasDerivAt p (u x) x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α) (Or.inl hx.ne')).const_mul t using 1
    unfold u;ring
  have hu:HasDerivAt u du x:=by
    convert (Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hx.ne')).const_mul (t*α) using 1
    unfold du;rw [show α-1-1=α-2 by ring,mul_assoc]
  have H:= (hd.ofReal_comp.add ((hu.mul hw).ofReal_comp.mul_const Complex.I)).mul (actualPhaseExp_hasDeriv hp)
  rw [show shortLowWaveD α s γ N t =
    (fun y=>((deriv w y:ℝ):ℂ)+((u y*w y:ℝ):ℂ)*Complex.I)*actualPhaseExp p from rfl]
  convert H using 1
  unfold shortLowWaveDD
  dsimp only [Pi.add_apply,Pi.mul_apply,u,du,w,p]
  push_cast
  linear_combination -((t:ℂ)*(α:ℂ)*((x^(α-1):ℝ):ℂ))^2*(shortScaledCutoffAmplitude false s γ N x:ℂ)*actualPhaseExp (fun y=>t*y^α) x * Complex.I_mul_I

def shortLowDiffWave (α s γ N t:ℝ):ℝ→ℂ:=shortLowWave α s γ N t-shortLowWave α s γ N 0
def shortLowDiffWaveD (α s γ N t:ℝ):ℝ→ℂ:=shortLowWaveD α s γ N t-shortLowWaveD α s γ N 0
def shortLowDiffWaveDD (α s γ N t:ℝ):ℝ→ℂ:=shortLowWaveDD α s γ N t-shortLowWaveDD α s γ N 0

theorem shortLowDiffWave_continuous {α:ℝ}(hα:0<α)(s γ N t:ℝ):
    Continuous (shortLowDiffWave α s γ N t):=(shortLowWave_continuous hα s γ N t).sub (shortLowWave_continuous hα s γ N 0)

theorem shortLowDiffWave_hasDeriv (α s γ N t:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (shortLowDiffWave α s γ N t) (shortLowDiffWaveD α s γ N t y) y:=
  (shortLowWave_hasDeriv α s γ N t hy).sub (shortLowWave_hasDeriv α s γ N 0 hy)

theorem shortLowDiffWaveD_hasDeriv (α s γ N t:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (shortLowDiffWaveD α s γ N t) (shortLowDiffWaveDD α s γ N t y) y:=
  (shortLowWaveD_hasDeriv α s γ N t hy).sub (shortLowWaveD_hasDeriv α s γ N 0 hy)

theorem shortLowWaveDD_continuousOn (α s γ N t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (shortLowWaveDD α s γ N t) (Icc a b):=by
  unfold shortLowWaveDD
  have hw:= (shortScaledCutoffAmplitude_smooth false s γ N).continuous.continuousOn (s:=Icc a b)
  have hd:ContinuousOn (deriv (shortScaledCutoffAmplitude false s γ N)) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (shortScaledCutoffAmplitude_smooth false s γ N)).2.continuous.continuousOn
  have hdd:ContinuousOn (deriv (deriv (shortScaledCutoffAmplitude false s γ N))) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (shortScaledCutoffAmplitude_smooth false s γ N)).2).2.continuous.continuousOn
  have hp (p:ℝ):ContinuousOn (fun x:ℝ=>x^p) (Icc a b):=actualRpow_continuousOn_positive ha p
  exact (((Complex.continuous_ofReal.comp_continuousOn hdd).add
    ((Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_const.mul (hp (α-1))).mul hd).add ((continuousOn_const.mul (hp (α-2))).mul hw))).mul continuousOn_const)).sub
    (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.mul (hp (α-1))).pow 2).mul hw))).mul
      (actualPhaseExp_continuousOn (continuousOn_const.mul (hp α)))

theorem shortLowDiffWaveDD_continuousOn (α s γ N t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (shortLowDiffWaveDD α s γ N t) (Icc a b):=
  (shortLowWaveDD_continuousOn α s γ N t ha).sub (shortLowWaveDD_continuousOn α s γ N 0 ha)

theorem shortLowAmplitude_vanish {s γ N y:ℝ}(hy:3<y):
    shortScaledCutoffAmplitude false s γ N=ᶠ[𝓝 y] (fun _=>0):=by
  filter_upwards [Ioi_mem_nhds hy] with z hz
  have hB:actualFarBump z=0:=by
    apply actualFarBump.zero_of_le_dist
    change (3:ℝ)≤dist z 0
    rw [Real.dist_eq,sub_zero,abs_of_pos (show 0<z from zero_lt_three.trans hz)]
    exact hz.le
  simp [shortScaledCutoffAmplitude,shortTimeCutoff,hB]

theorem shortLowDiffWave_zero_jet (α s γ N t:ℝ):
    shortLowDiffWave α s γ N t 4=0 ∧ shortLowDiffWaveD α s γ N t 4=0:=by
  have H:=shortLowAmplitude_vanish (s:=s) (γ:=γ) (N:=N) (y:=4) (by norm_num)
  have H₀:=H.eq_of_nhds
  have H₁:deriv (shortScaledCutoffAmplitude false s γ N) 4=0:=by rw [H.deriv_eq,deriv_const]
  unfold shortLowDiffWave shortLowDiffWaveD shortLowWave shortLowWaveD
  simp [H₀,H₁]

end
end R532
