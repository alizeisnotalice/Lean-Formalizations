module
public import R532.ActualBlowupNearPower

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_main_log {α ε t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    ‖actualFractionalStationaryMain α (α/2) (1+ε) 0 0 t r‖=
      actualBlowupCoefficient α*Real.sqrt t/r*(actualLogLevel 1 (actualStarFrequency α t r))^(-1-ε):=by
  rw [actualBlowup_main_modulus hα hα1 ht hr,sub_self,Real.rpow_zero]
  simp only [actualLogWeight,Real.rpow_zero,mul_one,one_div]
  rw [show -1-ε= -(1+ε) by ring,Real.rpow_neg (actualLogLevel_pos _ _).le]

theorem actualBlowup_logProfile_pos {α ε r:ℝ}(hα:0<α)(hα1:α<1)(hr:0<r)(hr1:r<1):
    0<actualBlowupLogProfile α ε r:=by
  have hU:0<Real.log (1/r):=Real.log_pos ((one_lt_div hr).2 (by simpa using hr1))
  unfold actualBlowupLogProfile
  exact mul_pos (mul_pos (mul_pos (actualBlowupCoefficient_pos hα hα1) (Real.rpow_pos_of_pos (sub_pos.mpr hα1) _))
    (inv_pos.mpr hr)) (Real.rpow_pos_of_pos hU _)

theorem actualBlowup_log_large_time {α ε η t r:ℝ}(hα:0<α)(hα1:α<1)(hε:0≤ε)(hε1:ε≤1)
    (hη:0<η)(hη1:η<1)(ht:0<t)(ht1:t≤1)(hr:0<r)(hr1:r<1)
    (hL:(1-η)*Real.log (1/r)/(1-α)≤actualLogLevel 1 (actualStarFrequency α t r)):
    ‖actualFractionalStationaryMain α (α/2) (1+ε) 0 0 t r‖≤
      (1-η)^(-2:ℝ)*actualBlowupLogProfile α ε r:=by
  have hU:0<Real.log (1/r):=Real.log_pos ((one_lt_div hr).2 (by simpa using hr1))
  let K:=(1-η)*Real.log (1/r)/(1-α)
  have hK:0<K:=by dsimp[K];positivity
  have hR:actualBlowupCoefficient α/r≥0:=div_nonneg (actualBlowupCoefficient_pos hα hα1).le hr.le
  rw [actualBlowup_main_log hα hα1 ht hr]
  have hT:Real.sqrt t≤1:=by simpa using Real.sqrt_le_sqrt ht1
  calc
    _≤actualBlowupCoefficient α/r*K^(-1-ε):=by
      apply mul_le_mul
      · simpa only [mul_one] using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT (actualBlowupCoefficient_pos hα hα1).le) hr.le
      · exact Real.rpow_le_rpow_of_nonpos hK hL (by linarith)
      · exact Real.rpow_nonneg (actualLogLevel_pos _ _).le _
      · exact hR
    _=(1-η)^(-1-ε)*actualBlowupLogProfile α ε r:=by
      unfold actualBlowupLogProfile K
      rw [Real.div_rpow (by positivity) (by linarith : 0≤1-α),Real.mul_rpow (by linarith :0≤1-η) hU.le,
        show -1-ε= -(1+ε) by ring,Real.rpow_neg (sub_nonneg.mpr hα1.le)]
      simp only [div_eq_mul_inv,inv_inv]
      ring
    _≤_:=mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hη1) (by linarith) (by linarith))
      (actualBlowup_logProfile_pos hα hα1 hr hr1).le

theorem actualBlowup_log_time_one_lower {α ε η r:ℝ}(hα:0<α)(hα1:α<1)(hε:0≤ε)(hε1:ε≤1)
    (hη:0<η)(hr:0<r)(hr1:r<1)
    (hL:actualLogLevel 1 (actualStarFrequency α 1 r)≤(1+η)*Real.log (1/r)/(1-α)):
    (1+η)^(-2:ℝ)*actualBlowupLogProfile α ε r≤
      ‖actualFractionalStationaryMain α (α/2) (1+ε) 0 0 1 r‖:=by
  have hU:0<Real.log (1/r):=Real.log_pos ((one_lt_div hr).2 (by simpa using hr1))
  let K:=(1+η)*Real.log (1/r)/(1-α)
  have hK:0<K:=by dsimp[K];positivity
  have hR:actualBlowupCoefficient α/r≥0:=div_nonneg (actualBlowupCoefficient_pos hα hα1).le hr.le
  rw [actualBlowup_main_log hα hα1 zero_lt_one hr,Real.sqrt_one,mul_one]
  calc
    _≤(1+η)^(-1-ε)*actualBlowupLogProfile α ε r:=mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (actualBlowup_logProfile_pos hα hα1 hr hr1).le
    _=actualBlowupCoefficient α/r*K^(-1-ε):=by
      unfold actualBlowupLogProfile K
      rw [Real.div_rpow (by positivity) (by linarith :0≤1-α),Real.mul_rpow (by positivity :0≤1+η) hU.le,
        show -1-ε= -(1+ε) by ring,Real.rpow_neg (sub_nonneg.mpr hα1.le)]
      simp only [div_eq_mul_inv,inv_inv]
      ring
    _≤_:=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (actualLogLevel_pos _ _) hL (by linarith)) hR

theorem actualBlowup_log_small_time {α ε η t r:ℝ}(hα:0<α)(hα1:α<1)(hε:0≤ε)
    (hη:0<η)(ht:0<t)(hr:0<r)(hT:t≤r^(η/2)):
    ‖actualFractionalStationaryMain α (α/2) (1+ε) 0 0 t r‖≤actualBlowupCoefficient α*r^(η/4-1):=by
  rw [actualBlowup_main_log hα hα1 ht hr]
  have hS:Real.sqrt t≤r^(η/4):=by
    refine (Real.sqrt_le_sqrt hT).trans_eq ?_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr.le]
    congr 1 <;> ring
  have hC:=actualBlowupCoefficient_pos hα hα1
  have hW:(actualLogLevel 1 (actualStarFrequency α t r))^(-1-ε)≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (actualLogLevel_ge_one _ _) (by linarith)
  calc
    _≤actualBlowupCoefficient α*r^(η/4)/r*1:=mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hC.le) hr.le)
      hW (Real.rpow_nonneg (actualLogLevel_pos _ _).le _) (by positivity)
    _=_:=by rw [mul_one,Real.rpow_sub hr,Real.rpow_one,mul_div_assoc]

end
end R532
