module
public import R532.ActualKernelFarCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFarCurvatureD (α t x:ℝ):ℝ:=α*t*(α-1)*(α-2)*x^(α-3)

theorem actualFarCurvature_hasDeriv (α t:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (actualEnvelopeCurvature α t) (actualFarCurvatureD α t x) x:=by
  unfold actualEnvelopeCurvature actualFarCurvatureD
  convert (Real.hasDerivAt_rpow_const (p:=α-2) (Or.inl hx.ne')).const_mul (α*t*(α-1)) using 1
  rw [show α-2-1=α-3 by ring,mul_assoc]

theorem actualFarCurvatureD_continuousOn (α t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (actualFarCurvatureD α t) (Icc a b):=
  continuousOn_const.mul (actualRpow_continuousOn_positive ha _)

/-- For true phase ±rx+t x^α, the high frequency slope is bounded away
from zero, with two differentiated curvature bounds. -/
theorem actualFarPhase_bounds {α δ r t x:ℝ}(hα:0<α)(hα1:α<1)
    (hδ:δ=1∨δ= -1)(hr:1≤r)(ht:|t| ≤ 1)(hx:1≤x):
    (1-α)*r≤|actualEnvelopeSlope α (δ*r) t x| ∧
    |actualEnvelopeCurvature α t x|≤1/x ∧
    |actualFarCurvatureD α t x|≤2/x^2:=by
  have hx0:0<x:=zero_lt_one.trans_le hx
  have hδabs:|δ|=1:=by rcases hδ with h|h <;> rw [h] <;> norm_num
  have hT:|α*t|≤α:=by rw [abs_mul,abs_of_pos hα];simpa using mul_le_mul_of_nonneg_left ht hα.le
  have hP:x^(α-1)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hx (sub_nonpos.mpr hα1.le)
  have H:|α*t*x^(α-1)|≤α:=by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hx0.le _)).trans
      (by simpa using mul_le_mul_of_nonneg_left hP hα.le)
  have hS:|δ*r|≤|actualEnvelopeSlope α (δ*r) t x|+|α*t*x^(α-1)|:=by
    have hh:=abs_sub_abs_le_abs_sub (δ*r) (α*t*x^(α-1))
    have hA:=abs_add_le (δ*r+α*t*x^(α-1)) (-(α*t*x^(α-1)))
    simp only [abs_neg,show δ*r+α*t*x^(α-1)+ -(α*t*x^(α-1))=δ*r by ring] at hA
    exact hA
  rw [abs_mul,hδabs,one_mul,abs_of_pos (zero_lt_one.trans_le hr)] at hS
  have hαr:α≤α*r:=by simpa using mul_le_mul_of_nonneg_left hr hα.le
  have hP1:x^(α-2)≤1/x:=by
    calc
      _≤x^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _=_:=by rw [Real.rpow_neg_one,one_div]
  have hP2:x^(α-3)≤1/x^2:=by
    calc
      _≤x^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _=_:=by rw [Real.rpow_neg hx0.le,Real.rpow_two,one_div]
  have hT1:|α*t*(α-1)|≤1:=by
    rw [abs_mul,abs_of_neg (sub_neg.mpr hα1),neg_sub]
    exact (mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hα1.le)).trans
      (by nlinarith only [hα.le,hα1.le,sq_nonneg α])
  refine ⟨by nlinarith only [hS,H,hαr],?_,?_⟩
  · unfold actualEnvelopeCurvature
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) hT1).trans hP1
  · unfold actualFarCurvatureD
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have H2:|α*t*(α-1)*(α-2)|≤2:=by
      rw [abs_mul,abs_of_neg (show α-2<0 by linarith),neg_sub]
      exact (mul_le_mul_of_nonneg_right hT1 (by linarith)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg hx0.le _)).trans
      (by simpa [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left hP2 (by norm_num : (0:ℝ)≤2))

/-- Actual integration of a positive inverse power on each finite tail. -/
theorem actualFar_power_integral {β a b:ℝ}(hβ:0<β)(ha:0<a)(hab:a≤b):
    (∫x in a..b,x^(-β-1))≤a^(-β)/β:=by
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hab];exact fun h=>not_le_of_gt ha h.1⟩),
    show -β-1+1= -β by ring,div_neg,←neg_div]
  apply (div_le_div_iff_of_pos_right hβ).2
  linarith [Real.rpow_nonneg (ha.trans_le hab).le (-β)]

end
end R532
