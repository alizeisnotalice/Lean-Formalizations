module
public import R532.ActualAnnulusKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem actualRpow_continuousOn_positive {a b:ℝ}(ha:0<a)(r:ℝ):
    ContinuousOn (fun x:ℝ=>x^r) (Icc a b):=fun x hx=>
  (Real.continuousAt_rpow_const x r (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt

def actualFractionalPhase {a b α:ℝ}(ha:0<a)(hab:a≤b)(hα:0<α)(hα1:α<1):ActualAnnulusPhase a b where
  phi x:=x^α
  dphi x:=α*x^(α-1)
  ddphi x:=α*(α-1)*x^(α-2)
  dddphi x:=α*(α-1)*(α-2)*x^(α-3)
  m₁:=α*b^(α-1)
  M₁:=α*a^(α-1)
  m₂:=α*(1-α)*b^(α-2)
  M₂:=α*(1-α)*a^(α-2)+α*(1-α)*(2-α)*a^(α-3)
  hphi:=actualRpow_continuousOn_positive ha _
  hdphi:=continuousOn_const.mul (actualRpow_continuousOn_positive ha _)
  hddphi:=continuousOn_const.mul (actualRpow_continuousOn_positive ha _)
  hdddphi:=continuousOn_const.mul (actualRpow_continuousOn_positive ha _)
  hD x hx:=by
    simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p:=α) (Or.inl (ha.trans_le hx.1).ne'))
  hDD x hx:=by
    have H:HasDerivAt (fun y:ℝ=>α*y^(α-1)) (α*((α-1)*x^(α-1-1))) x:=
      (Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl (ha.trans_le hx.1).ne')).const_mul α
    convert H using 1
    rw [show α-1-1=α-2 by ring,mul_assoc]
  hDDD x hx:=by
    have H:HasDerivAt (fun y:ℝ=>α*(α-1)*y^(α-2)) ((α*(α-1))*((α-2)*x^(α-2-1))) x:=
      (Real.hasDerivAt_rpow_const (p:=α-2) (Or.inl (ha.trans_le hx.1).ne')).const_mul (α*(α-1))
    convert H using 1
    rw [show α-2-1=α-3 by ring,mul_assoc]
  hm₁:=mul_pos hα (Real.rpow_pos_of_pos (ha.trans_le hab) _)
  hM₁:=mul_pos hα (Real.rpow_pos_of_pos ha _)
  hm₂:=mul_pos (mul_pos hα (sub_pos.mpr hα1)) (Real.rpow_pos_of_pos (ha.trans_le hab) _)
  hM₂:=add_nonneg (mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hα1.le)) (Real.rpow_nonneg ha.le _))
    (mul_nonneg (mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hα1.le)) (by linarith)) (Real.rpow_nonneg ha.le _))
  hfirst x hx:=by
    have hX:=ha.trans_le hx.1
    rw [abs_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hX.le _))]
    exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX hx.2 (by linarith)) hα.le,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)) hα.le⟩
  hsecond:=Or.inr (fun x hx=>by
    have H:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hx.2
      (show α-2≤0 by linarith)) (mul_nonneg hα.le (sub_nonneg.mpr hα1.le))
    change α*(α-1)*x^(α-2)≤ -(α*(1-α)*b^(α-2))
    linarith only [H])
  hupper x hx:=by
    have hX:=ha.trans_le hx.1
    have h₂:=Real.rpow_le_rpow_of_nonpos ha hx.1 (show α-2≤0 by linarith)
    have h₃:=Real.rpow_le_rpow_of_nonpos ha hx.1 (show α-3≤0 by linarith)
    have hA:0≤α*(1-α):=mul_nonneg hα.le (sub_nonneg.mpr hα1.le)
    have hB:0≤α*(1-α)*(2-α):=mul_nonneg hA (by linarith)
    change |α*(α-1)*x^(α-2)|≤_∧|α*(α-1)*(α-2)*x^(α-3)|≤_
    rw [show α*(α-1)= -(α*(1-α)) by ring,neg_mul,abs_neg,
      abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hX.le _)),
      show -(α*(1-α))*(α-2)=α*(1-α)*(2-α) by ring,
      abs_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hX.le _))]
    constructor
    · exact (mul_le_mul_of_nonneg_left h₂ hA).trans (le_add_of_nonneg_right (mul_nonneg hB (Real.rpow_nonneg ha.le _)))
    · exact (mul_le_mul_of_nonneg_left h₃ hB).trans (le_add_of_nonneg_left (mul_nonneg hA (Real.rpow_nonneg ha.le _)))

theorem actualFractionalPhase_value {a b α:ℝ}(ha:0<a)(hab:a≤b)(hα:0<α)(hα1:α<1)
    (x:ℝ)(hx:x∈Icc a b):
    (actualFractionalPhase ha hab hα hα1).phi x=|x|^α:=by
  rw [abs_of_pos (ha.trans_le hx.1)]
  rfl

theorem actualFractionalScale_ratio {N α:ℝ}(hN:0<N):
    N/N^α=N^(1-α):=by rw [Real.rpow_sub hN,Real.rpow_one]

end
end R532
