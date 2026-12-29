module
public import R532.ActualBesselWeightBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualWeightLogDifference_global_bound (j:ℕ){N y:ℝ}(hN:0<N)(hy:0<y):
    |deriv (actualWeightLogDifference j N) (y-1)|≤1/y:=by
  rw [(actualWeightLogDifference_hasDeriv j N (y-1)).deriv,show 1+(y-1)=y by ring,
    abs_mul,abs_of_pos hN]
  calc
    _ ≤ N*(1/(N*y)):=mul_le_mul_of_nonneg_left (actualLogLevel_logderiv_bound j (mul_pos hN hy)) hN.le
    _ = _ :=by field_simp

theorem actualWeightLogAmplitude_global_deriv (s γ κ τ:ℝ){N y:ℝ}(hN:0<N)(hy:0<y):
    |deriv (actualWeightLogAmplitude s γ κ τ N) (y-1)|≤(|s|+|γ|+|κ|+|τ|)/y:=by
  let x:=y-1
  let d:=fun j=>deriv (actualWeightLogDifference j N) x
  have HD(j:ℕ):HasDerivAt (actualWeightLogDifference j N) (d j) x:=
    ((actualWeightLogDifference_smooth j N).differentiable (by simp) x).hasDerivAt
  have HE:HasDerivAt (actualWeightLogAmplitude s γ κ τ N)
      (-s*d 0-γ*d 1-κ*d 2-τ*d 3) x:=by
    rw [show actualWeightLogAmplitude s γ κ τ N =
      ((fun y=> -s*actualWeightLogDifference 0 N y) -
       (fun y=>γ*actualWeightLogDifference 1 N y)) -
       (fun y=>κ*actualWeightLogDifference 2 N y) -
       (fun y=>τ*actualWeightLogDifference 3 N y) from rfl]
    exact ((((HD 0).const_mul (-s)).sub ((HD 1).const_mul γ)).sub ((HD 2).const_mul κ)).sub ((HD 3).const_mul τ)
  change |deriv (actualWeightLogAmplitude s γ κ τ N) x|≤_
  rw [HE.deriv]
  have H(j:ℕ):|d j|≤1/y:=actualWeightLogDifference_global_bound j hN hy
  have hAbs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  calc
    _ ≤ |-s*d 0-γ*d 1-κ*d 2|+|τ*d 3|:=hAbs _ _
    _ ≤ (|-s*d 0-γ*d 1|+|κ*d 2|)+|τ*d 3|:=add_le_add_left (hAbs _ _) _
    _ ≤ ((|-s*d 0|+|γ*d 1|)+|κ*d 2|)+|τ*d 3|:=add_le_add_left (add_le_add_left (hAbs _ _) _) _
    _ ≤ _ := by
      simp only [abs_mul,abs_neg,add_div]
      exact add_le_add (add_le_add (add_le_add
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 0) (abs_nonneg s))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 1) (abs_nonneg γ)))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 2) (abs_nonneg κ)))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 3) (abs_nonneg τ))

theorem actualBesselWeight_deriv_bound (s γ κ τ:ℝ){N y:ℝ}(hN:0<N)(hy:0<y):
    |deriv (actualBesselWeight s γ κ τ N) y|≤
      actualBesselWeight s γ κ τ N y*(|s|+|γ|+|κ|+|τ|)/y:=by
  let B:=actualWeightLogAmplitude s γ κ τ N
  have HD:HasDerivAt (actualWeightAmplitude s γ κ τ N)
      (Real.exp (B (y-1))*deriv B (y-1)) (y-1):=
    ((actualWeightLogAmplitude_smooth s γ κ τ N).differentiable (by simp) (y-1)).hasDerivAt.exp
  have H:HasDerivAt (actualBesselWeight s γ κ τ N)
      (actualBesselWeight s γ κ τ N y*deriv B (y-1)) y:=by
    rw [show actualBesselWeight s γ κ τ N=(fun z=>actualWeightAmplitude s γ κ τ N (z-1)) from rfl]
    simpa only [Function.comp_def,mul_one,id_eq,actualBesselWeight,actualWeightAmplitude,B] using HD.comp y ((hasDerivAt_id y).sub_const 1)
  rw [H.deriv,abs_mul,abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (actualWeightLogAmplitude_global_deriv s γ κ τ hN hy)
    (actualBesselWeight_pos s γ κ τ N y).le

theorem actualBesselWeight_integral_deriv_tail {s ε C:ℝ}(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (γ κ τ:ℝ){N R S:ℝ}(hN:1≤N)(hR:1≤R)(hRS:R≤S)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    (∫y in R..S,|deriv (actualBesselWeight s γ κ τ N) y|)≤
      C*(|s|+|γ|+|κ|+|τ|)/(s-ε)*R^(-s+ε):=by
  let D:=|s|+|γ|+|κ|+|τ|
  have hD:0≤D:=by dsimp[D];positivity
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hS0:0<S:=hR0.trans_le hRS
  let w:=actualBesselWeight s γ κ τ N
  have hSmooth:ContDiff ℝ 1 w:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have hI:IntervalIntegrable (fun y=>|deriv w y|) volume R S:=
    hSmooth.continuous_deriv_one.abs.intervalIntegrable R S
  have hI':IntervalIntegrable (fun y=>C*D*y^(-s+ε-1)) volume R S:=
    (continuousOn_const.mul (actualRpow_continuousOn_positive hR0 _)).intervalIntegrable_of_Icc hRS
  have hDer(y)(hy:y∈Icc R S):|deriv w y|≤C*D*y^(-s+ε-1):=by
    have hy0:0<y:=hR0.trans_le hy.1
    have H:=actualBesselWeight_deriv_bound s γ κ τ (zero_lt_one.trans_le hN) hy0
    change |deriv w y|≤_
    refine H.trans ?_
    change w y*D/y≤_
    calc
      _ ≤ C*y^(-s+ε)*D/y:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hBound y (hR.trans hy.1)) hD) hy0.le
      _ = _:=by rw [Real.rpow_sub hy0,Real.rpow_one];ring
  have hInt:=intervalIntegral.integral_mono_on hRS hI hI' hDer
  rw [intervalIntegral.integral_const_mul] at hInt
  have hPow:∫y in R..S,y^(-s+ε-1)=(S^(-s+ε)-R^(-s+ε))/(-s+ε):=by
    rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hRS];exact fun h=>not_le_of_gt hR0 h.1⟩),
      show -s+ε-1+1= -s+ε by ring]
  rw [hPow] at hInt
  have H: (S^(-s+ε)-R^(-s+ε))/(-s+ε)≤R^(-s+ε)/(s-ε):=by
    have he:0<s-ε:=sub_pos.mpr hεs
    rw [show -s+ε= -(s-ε) by ring,div_neg,←neg_div]
    apply (div_le_div_iff_of_pos_right he).2
    linarith [Real.rpow_nonneg hS0.le (-(s-ε))]
  calc
    _ ≤ C*D*(R^(-s+ε)/(s-ε)):=hInt.trans (mul_le_mul_of_nonneg_left H (mul_nonneg hC.le hD))
    _ = _:=by dsimp[D];ring

theorem actualBesselWeight_interval_tail {s ε C:ℝ}(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (γ κ τ:ℝ){N R S:ℝ}(hN:1≤N)(hR:1≤R)(hRS:R≤S)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖∫y in R..S,(actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp id y‖≤
      4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))*R^(-s+ε):=by
  let w:=actualBesselWeight s γ κ τ N
  have hW:ContDiff ℝ 1 w:=(actualBesselWeight_smooth s γ κ τ N).of_le (by simp)
  have H:=actualOscillation_first_weighted hRS (show (0:ℝ)<1 by norm_num)
    id (fun _:ℝ=>1) (fun _:ℝ=>0) continuous_id.continuousOn continuousOn_const continuousOn_const
    (fun x _=>hasDerivAt_id x) (fun x _=>hasDerivAt_const x (1:ℝ))
    (fun _ _=>by norm_num) (Or.inl fun _ _=>le_rfl)
    (fun y=>(w y:ℂ)) (fun y=>((deriv w y:ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hW.continuous.continuousOn)
    (Complex.continuous_ofReal.comp_continuousOn hW.continuous_deriv_one.continuousOn)
    (fun y _=>(hW.differentiable (by norm_num) y).hasDerivAt.ofReal_comp)
  simp only [Complex.norm_real,Real.norm_eq_abs,div_one] at H
  rw [abs_of_pos (show 0<w S from actualBesselWeight_pos s γ κ τ N S)] at H
  have hS:w S≤C*R^(-s+ε):=(hBound S (hR.trans hRS)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hR) hRS (by linarith)) hC.le)
  have hI:=actualBesselWeight_integral_deriv_tail hs hε hεs hC γ κ τ hN hR hRS hBound
  change (∫y in R..S,|deriv w y|)≤_ at hI
  refine H.trans ?_
  calc
    _ ≤ 4*(C*R^(-s+ε)+C*(|s|+|γ|+|κ|+|τ|)/(s-ε)*R^(-s+ε)):=mul_le_mul_of_nonneg_left (add_le_add hS hI) (by norm_num)
    _ = _:=by ring

end
end R532
