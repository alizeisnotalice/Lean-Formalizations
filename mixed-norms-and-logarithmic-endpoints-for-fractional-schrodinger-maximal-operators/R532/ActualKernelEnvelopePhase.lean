module
public import R532.ActualLogWeightPowerComparability

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualEnvelopePhase (α δ T y:ℝ):ℝ:=δ*y+T*y^α
def actualEnvelopeSlope (α δ T y:ℝ):ℝ:=δ+α*T*y^(α-1)
def actualEnvelopeCurvature (α T y:ℝ):ℝ:=α*T*(α-1)*y^(α-2)

def actualEnvelopeOscillation (α δ s γ κ τ N T y:ℝ):ℂ:=
  (actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp (actualEnvelopePhase α δ T) y

theorem actualEnvelopePhase_continuous {α:ℝ}(hα:0<α)(δ T:ℝ):
    Continuous (actualEnvelopePhase α δ T):=
  (continuous_const.mul continuous_id).add (continuous_const.mul (Real.continuous_rpow_const hα.le))

theorem actualEnvelopeOscillation_continuous {α:ℝ}(hα:0<α)(δ s γ κ τ N T:ℝ):
    Continuous (actualEnvelopeOscillation α δ s γ κ τ N T):=by
  unfold actualEnvelopeOscillation actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualBesselWeight_smooth s γ κ τ N).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (actualEnvelopePhase_continuous hα δ T)).mul continuous_const))

theorem actualEnvelopePhase_hasDeriv (α δ T:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (actualEnvelopePhase α δ T) (actualEnvelopeSlope α δ T y) y:=by
  rw [show actualEnvelopePhase α δ T=(fun y:ℝ=>δ*y)+(fun y:ℝ=>T*y^α) from rfl]
  have H:=((hasDerivAt_id y).const_mul δ).add
    ((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hy.ne')).const_mul T)
  convert H using 1
  · funext z;rfl
  · unfold actualEnvelopeSlope
    ring

theorem actualEnvelopeSlope_hasDeriv (α δ T:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (actualEnvelopeSlope α δ T) (actualEnvelopeCurvature α T y) y:=by
  unfold actualEnvelopeSlope actualEnvelopeCurvature
  have H:=((Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hy.ne')).const_mul (α*T)).const_add δ
  convert H using 1
  rw [show α-1-1=α-2 by ring,mul_assoc]

theorem actualEnvelopeSlope_continuousOn (α δ T:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (actualEnvelopeSlope α δ T) (Icc a b):=
  continuousOn_const.add (continuousOn_const.mul (actualRpow_continuousOn_positive ha _))

theorem actualEnvelopeCurvature_continuousOn (α T:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (actualEnvelopeCurvature α T) (Icc a b):=
  continuousOn_const.mul (actualRpow_continuousOn_positive ha _)

theorem actualEnvelopeCurvature_nonpos {α T y:ℝ}(hα:0<α)(hα1:α<1)(hT:0≤T)(hy:0<y):
    actualEnvelopeCurvature α T y≤0:=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le hT)
    (sub_nonpos.mpr hα1.le)) (Real.rpow_nonneg hy.le _)

def actualEnvelopeLeft (α T:ℝ):ℝ:=(α*T/2)^(1/(1-α))
def actualEnvelopeRight (α T:ℝ):ℝ:=(2*α*T)^(1/(1-α))

theorem actualEnvelopeRight_pos {α T:ℝ}(hα:0<α)(hT:0<T):0<actualEnvelopeRight α T:=
  Real.rpow_pos_of_pos (by positivity) _
theorem actualEnvelopeLeft_pos {α T:ℝ}(hα:0<α)(hT:0<T):0<actualEnvelopeLeft α T:=
  Real.rpow_pos_of_pos (by positivity) _

theorem actualEnvelopeLeft_power {α T:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T):
    (actualEnvelopeLeft α T)^(1-α)=α*T/2:=by
  unfold actualEnvelopeLeft
  rw [←Real.rpow_mul (by positivity),one_div,mul_comm ((1-α)⁻¹),mul_inv_cancel₀ (sub_pos.mpr hα1).ne',Real.rpow_one]

theorem actualEnvelopeRight_power {α T:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T):
    (actualEnvelopeRight α T)^(1-α)=2*α*T:=by
  unfold actualEnvelopeRight
  rw [←Real.rpow_mul (by positivity),one_div,mul_comm ((1-α)⁻¹),mul_inv_cancel₀ (sub_pos.mpr hα1).ne',Real.rpow_one]

theorem actualEnvelopeRight_eq (α T:ℝ)(hα:0<α)(hα1:α<1)(hT:0<T):
    actualEnvelopeRight α T=(4:ℝ)^(1/(1-α))*actualEnvelopeLeft α T:=by
  unfold actualEnvelopeRight actualEnvelopeLeft
  rw [←Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  ring

theorem actualEnvelopeLeft_le_Right {α T:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T):
    actualEnvelopeLeft α T≤actualEnvelopeRight α T:=by
  rw [actualEnvelopeRight_eq α T hα hα1 hT]
  exact le_mul_of_one_le_left (actualEnvelopeLeft_pos hα hT).le
    (Real.one_le_rpow (by norm_num) (one_div_nonneg.mpr (sub_nonneg.mpr hα1.le)))

theorem actualEnvelopeSlope_high {α T y:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hy:0<y)(hyR:actualEnvelopeRight α T≤y):
    1/2≤|actualEnvelopeSlope α (-1) T y|:=by
  have hp:=Real.rpow_le_rpow (actualEnvelopeRight_pos hα hT).le hyR (sub_nonneg.mpr hα1.le)
  rw [actualEnvelopeRight_power hα hα1 hT] at hp
  have H:α*T*y^(α-1)≤1/2:=by
    rw [show α-1= -(1-α) by ring,Real.rpow_neg hy.le,←div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hy _)).2
    linarith
  unfold actualEnvelopeSlope
  linarith [neg_le_abs (-1+α*T*y^(α-1))]

theorem actualEnvelopeSlope_low {α T y:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hy:0<y)(hyL:y≤actualEnvelopeLeft α T):
    1/2≤|actualEnvelopeSlope α (-1) T y|:=by
  have hp:=Real.rpow_le_rpow hy.le hyL (sub_nonneg.mpr hα1.le)
  rw [actualEnvelopeLeft_power hα hα1 hT] at hp
  have H:2≤α*T*y^(α-1):=by
    rw [show α-1= -(1-α) by ring,Real.rpow_neg hy.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hy _)).2
    linarith
  unfold actualEnvelopeSlope
  linarith [le_abs_self (-1+α*T*y^(α-1))]

theorem actualEnvelopeSlope_plus {α T y:ℝ}(hα:0<α)(hT:0≤T)(hy:0<y):
    1/2≤|actualEnvelopeSlope α 1 T y|:=by
  unfold actualEnvelopeSlope
  linarith [mul_nonneg (mul_nonneg hα.le hT) (Real.rpow_nonneg hy.le (α-1)),
    le_abs_self (1+α*T*y^(α-1))]

theorem actualEnvelopeCurvature_stationary {α T y:ℝ}(hα:0<α)(hα1:α<1)(hT:0<T)
    (hy:0<y)(hyR:y≤actualEnvelopeRight α T):
    actualEnvelopeCurvature α T y≤ -((1-α)/(2*actualEnvelopeRight α T)):=by
  let b:=actualEnvelopeRight α T
  have hb:0<b:=actualEnvelopeRight_pos hα hT
  have H:=Real.rpow_le_rpow_of_nonpos hy hyR (show α-2≤0 by linarith)
  have HH:=mul_le_mul_of_nonneg_left H (show 0≤α*T*(1-α) by positivity)
  have hPow:b^(1-α)=2*α*T:=actualEnvelopeRight_power hα hα1 hT
  have hB:b^(α-2)=1/(2*α*T*b):=by
    rw [show α-2= -(1-α)-1 by ring,Real.rpow_sub hb,Real.rpow_neg hb.le,Real.rpow_one,hPow]
    ring
  change b^(α-2)≤y^(α-2) at H
  change α*T*(1-α)*b^(α-2)≤α*T*(1-α)*y^(α-2) at HH
  rw [hB] at HH
  have hCoeff:α*T*(1-α)*(1/(2*α*T*b))=(1-α)/(2*b):=by field_simp
  rw [hCoeff] at HH
  unfold actualEnvelopeCurvature
  linarith only [HH]

end
end R532
