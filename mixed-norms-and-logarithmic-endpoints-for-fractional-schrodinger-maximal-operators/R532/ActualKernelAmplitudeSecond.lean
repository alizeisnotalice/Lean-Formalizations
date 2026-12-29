module
public import R532.ActualKernelWeightSecond

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualPhysicalLogAmplitude (s γ κ τ x:ℝ):ℝ:=
  -s*Real.log (actualLogLevel 0 x)-γ*Real.log (actualLogLevel 1 x)-
    κ*Real.log (actualLogLevel 2 x)-τ*Real.log (actualLogLevel 3 x)+
    γ*Real.log (actualLogLevel 1 1)+κ*Real.log (actualLogLevel 2 1)+τ*Real.log (actualLogLevel 3 1)

def actualPhysicalLogSlope (s γ κ τ x:ℝ):ℝ:=
  -s*actualLevelLogSlope 0 x-γ*actualLevelLogSlope 1 x-
    κ*actualLevelLogSlope 2 x-τ*actualLevelLogSlope 3 x

def actualPhysicalAmplitude (s γ κ τ:ℝ):ℝ→ℝ:=actualBesselWeight s γ κ τ 1

theorem actualPhysicalAmplitude_exp (s γ κ τ x:ℝ):
    actualPhysicalAmplitude s γ κ τ x=Real.exp (actualPhysicalLogAmplitude s γ κ τ x):=by
  unfold actualPhysicalAmplitude actualBesselWeight actualWeightAmplitude actualWeightLogAmplitude
    actualWeightLogDifference actualPhysicalLogAmplitude
  congr 1
  have H:1+(x-1)=x:=by ring
  rw [H]
  simp only [one_mul,max_eq_left le_rfl,Real.log_one,sub_zero,show (1:ℕ)≠0 by decide,
    show (2:ℕ)≠0 by decide,show (3:ℕ)≠0 by decide,ite_false,ite_true]
  ring

theorem actualPhysicalLogAmplitude_hasDeriv (s γ κ τ x:ℝ):
    HasDerivAt (actualPhysicalLogAmplitude s γ κ τ) (actualPhysicalLogSlope s γ κ τ x) x:=by
  let d:=fun j=>actualLevelLogSlope j x
  have H(j:ℕ):HasDerivAt (fun y=>Real.log (actualLogLevel j y)) (d j) x:=actualLogLevel_log_hasDeriv j x
  rw [show actualPhysicalLogAmplitude s γ κ τ =
      ((fun y=> -s*Real.log (actualLogLevel 0 y))-
        (fun y=>γ*Real.log (actualLogLevel 1 y))-
        (fun y=>κ*Real.log (actualLogLevel 2 y))-
        (fun y=>τ*Real.log (actualLogLevel 3 y)))+
      (fun _=>γ*Real.log (actualLogLevel 1 1))+
      (fun _=>κ*Real.log (actualLogLevel 2 1))+
      (fun _=>τ*Real.log (actualLogLevel 3 1)) from rfl]
  have HH:=((((((H 0).const_mul (-s)).sub ((H 1).const_mul γ)).sub ((H 2).const_mul κ)).sub ((H 3).const_mul τ)).add_const
    (γ*Real.log (actualLogLevel 1 1))).add_const (κ*Real.log (actualLogLevel 2 1))
  convert HH.add_const (τ*Real.log (actualLogLevel 3 1)) using 1
  · rfl

theorem actualPhysicalAmplitude_hasDeriv (s γ κ τ x:ℝ):
    HasDerivAt (actualPhysicalAmplitude s γ κ τ)
      (actualPhysicalAmplitude s γ κ τ x*actualPhysicalLogSlope s γ κ τ x) x:=by
  rw [show actualPhysicalAmplitude s γ κ τ=(fun y=>Real.exp (actualPhysicalLogAmplitude s γ κ τ y)) from
    funext (actualPhysicalAmplitude_exp s γ κ τ)]
  simpa [actualPhysicalAmplitude_exp] using (actualPhysicalLogAmplitude_hasDeriv s γ κ τ x).exp

theorem actualPhysicalAmplitude_derivative (s γ κ τ:ℝ):
    deriv (actualPhysicalAmplitude s γ κ τ)=
      actualPhysicalAmplitude s γ κ τ*actualPhysicalLogSlope s γ κ τ:=by
  funext x
  exact (actualPhysicalAmplitude_hasDeriv s γ κ τ x).deriv

theorem actualPhysicalLogSlope_hasDeriv (s γ κ τ x:ℝ):
    HasDerivAt (actualPhysicalLogSlope s γ κ τ)
      (-s*deriv (actualLevelLogSlope 0) x-γ*deriv (actualLevelLogSlope 1) x-
        κ*deriv (actualLevelLogSlope 2) x-τ*deriv (actualLevelLogSlope 3) x) x:=by
  rw [show actualPhysicalLogSlope s γ κ τ=
    (fun y=> -s*actualLevelLogSlope 0 y)-(fun y=>γ*actualLevelLogSlope 1 y)-
    (fun y=>κ*actualLevelLogSlope 2 y)-(fun y=>τ*actualLevelLogSlope 3 y) from rfl]
  have H(j:ℕ):HasDerivAt (actualLevelLogSlope j) (deriv (actualLevelLogSlope j) x) x:=
    ((actualLevelLogSlope_smooth j).differentiable (by simp) x).hasDerivAt
  exact ((((H 0).const_mul (-s)).sub ((H 1).const_mul γ)).sub ((H 2).const_mul κ)).sub ((H 3).const_mul τ)

theorem actualPhysicalAmplitude_second (s γ κ τ x:ℝ):
    deriv (deriv (actualPhysicalAmplitude s γ κ τ)) x=
      actualPhysicalAmplitude s γ κ τ x*((actualPhysicalLogSlope s γ κ τ x)^2+
        deriv (actualPhysicalLogSlope s γ κ τ) x):=by
  rw [actualPhysicalAmplitude_derivative]
  have H:= (actualPhysicalAmplitude_hasDeriv s γ κ τ x).mul
    (actualPhysicalLogSlope_hasDeriv s γ κ τ x)
  rw [H.deriv,(actualPhysicalLogSlope_hasDeriv s γ κ τ x).deriv]
  ring

theorem actualPhysicalLogSlope_bound (s γ κ τ:ℝ){x:ℝ}(hx:1≤x):
    |actualPhysicalLogSlope s γ κ τ x|≤(|s|+|γ|+|κ|+|τ|)/x:=by
  have hx0:0<x:=zero_lt_one.trans_le hx
  have H(j:ℕ):|actualLevelLogSlope j x|≤1/x:=actualLogLevel_logderiv_bound j hx0
  have hAbs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  unfold actualPhysicalLogSlope
  calc
    _≤|-s*actualLevelLogSlope 0 x-γ*actualLevelLogSlope 1 x-κ*actualLevelLogSlope 2 x|+|τ*actualLevelLogSlope 3 x|:=hAbs _ _
    _≤(|-s*actualLevelLogSlope 0 x-γ*actualLevelLogSlope 1 x|+|κ*actualLevelLogSlope 2 x|)+|τ*actualLevelLogSlope 3 x|:=
      add_le_add_left (hAbs _ _) _
    _≤((|-s*actualLevelLogSlope 0 x|+|γ*actualLevelLogSlope 1 x|)+|κ*actualLevelLogSlope 2 x|)+|τ*actualLevelLogSlope 3 x|:=
      add_le_add_left (add_le_add_left (hAbs _ _) _) _
    _≤_:=by
      simp only [abs_mul,abs_neg,add_div]
      exact add_le_add (add_le_add (add_le_add
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 0) (abs_nonneg s))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 1) (abs_nonneg γ)))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 2) (abs_nonneg κ)))
        (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (H 3) (abs_nonneg τ))

theorem actualPhysicalLogSlope_deriv_bound (s γ κ τ:ℝ){x:ℝ}(hx:1≤x):
    |deriv (actualPhysicalLogSlope s γ κ τ) x|≤(2*|s|+4*|γ|+6*|κ|+8*|τ|)/x^2:=by
  have H(j:ℕ):|deriv (actualLevelLogSlope j) x|≤(2+2*(j:ℝ))/x^2:=actualLevelLogSlope_deriv_bound j hx
  have hAbs (a b:ℝ):|a-b|≤|a|+|b|:=by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  rw [(actualPhysicalLogSlope_hasDeriv s γ κ τ x).deriv]
  calc
    _≤|-s*deriv (actualLevelLogSlope 0) x-γ*deriv (actualLevelLogSlope 1) x-κ*deriv (actualLevelLogSlope 2) x|+
        |τ*deriv (actualLevelLogSlope 3) x|:=hAbs _ _
    _≤(|-s*deriv (actualLevelLogSlope 0) x-γ*deriv (actualLevelLogSlope 1) x|+
        |κ*deriv (actualLevelLogSlope 2) x|)+|τ*deriv (actualLevelLogSlope 3) x|:=add_le_add_left (hAbs _ _) _
    _≤((|-s*deriv (actualLevelLogSlope 0) x|+|γ*deriv (actualLevelLogSlope 1) x|)+
        |κ*deriv (actualLevelLogSlope 2) x|)+|τ*deriv (actualLevelLogSlope 3) x|:=add_le_add_left (add_le_add_left (hAbs _ _) _) _
    _≤_:=by
      simp only [abs_mul,abs_neg,add_div]
      exact add_le_add (add_le_add (add_le_add
        (by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left (H 0) (abs_nonneg s))
        (by have Hj : |deriv (actualLevelLogSlope 1) x| ≤ (4:ℝ)/x^2 := (H 1).trans_eq (by norm_num);
            simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left Hj (abs_nonneg γ)))
        (by have Hj : |deriv (actualLevelLogSlope 2) x| ≤ (6:ℝ)/x^2 := (H 2).trans_eq (by norm_num);
            simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left Hj (abs_nonneg κ)))
        (by have Hj : |deriv (actualLevelLogSlope 3) x| ≤ (8:ℝ)/x^2 := (H 3).trans_eq (by norm_num);
            simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left Hj (abs_nonneg τ))

theorem actualPhysicalAmplitude_second_bound (s γ κ τ:ℝ){x:ℝ}(hx:1≤x):
    |deriv (deriv (actualPhysicalAmplitude s γ κ τ)) x|≤
      actualPhysicalAmplitude s γ κ τ x*((|s|+|γ|+|κ|+|τ|)^2+
        2*|s|+4*|γ|+6*|κ|+8*|τ|)/x^2:=by
  let D:=|s|+|γ|+|κ|+|τ|
  let E:=2*|s|+4*|γ|+6*|κ|+8*|τ|
  let w:=actualPhysicalAmplitude s γ κ τ
  let z:=actualPhysicalLogSlope s γ κ τ
  have hD:0≤D:=by dsimp[D];positivity
  have hx0:0<x:=zero_lt_one.trans_le hx
  have hw:0<w x:=actualBesselWeight_pos s γ κ τ 1 x
  rw [actualPhysicalAmplitude_second,abs_mul,abs_of_pos hw]
  have hZ : |actualPhysicalLogSlope s γ κ τ x ^ 2 + deriv (actualPhysicalLogSlope s γ κ τ) x| ≤ (D^2 + E)/x^2 := by
    change |z x ^ 2 + deriv z x| ≤ (D^2+E)/x^2
    have H:|z x|≤D/x:=actualPhysicalLogSlope_bound s γ κ τ hx
    have H':|deriv z x|≤E/x^2:=actualPhysicalLogSlope_deriv_bound s γ κ τ hx
    calc
      _ ≤ |z x^2|+|deriv z x|:=abs_add_le _ _
      _ ≤ (D/x)^2+E/x^2:=by
        rw [abs_pow]
        exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) H _) H'
      _ = _:=by rw [div_pow,←add_div]
  have hE: D^2+E=(|s|+|γ|+|κ|+|τ|)^2+2*|s|+4*|γ|+6*|κ|+8*|τ| := by dsimp [D,E];ring
  rw [hE] at hZ
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hZ hw.le

end
end R532
