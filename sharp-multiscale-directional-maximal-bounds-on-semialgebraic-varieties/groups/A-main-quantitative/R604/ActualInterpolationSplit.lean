module
public import R604.ActualPlaneTheorem12
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

def interpolationHigh {X:Type*}(f:X→ℂ)(r:ℝ):X→ℂ:=fun x=>if r<‖f x‖ then f x else 0
def interpolationLow {X:Type*}(f:X→ℂ)(r:ℝ):X→ℂ:=fun x=>if r<‖f x‖ then 0 else f x

theorem interpolationSplit_add {X:Type*}(f:X→ℂ)(r:ℝ):
    interpolationHigh f r+interpolationLow f r=f:=by
  funext x;unfold interpolationHigh interpolationLow;simp only [Pi.add_apply];split <;> simp_all

theorem interpolationHigh_measurable {X:Type*}[MeasurableSpace X]{f:X→ℂ}(hf:Measurable f)(r:ℝ):
    Measurable (interpolationHigh f r):=
  Measurable.ite (measurableSet_lt measurable_const hf.norm) hf measurable_const

theorem interpolationLow_measurable {X:Type*}[MeasurableSpace X]{f:X→ℂ}(hf:Measurable f)(r:ℝ):
    Measurable (interpolationLow f r):=
  Measurable.ite (measurableSet_lt measurable_const hf.norm) measurable_const hf

theorem interpolationHigh_mass {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}(hf:Measurable f)(r:ℝ):
    (∫⁻x,ENNReal.ofReal ‖interpolationHigh f r x‖∂μ)=
      ∫⁻x in {x|r<‖f x‖},ENNReal.ofReal ‖f x‖∂μ:=by
  rw [←lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  apply lintegral_congr
  intro x;unfold interpolationHigh;by_cases h:r<‖f x‖
  · rw [if_pos h,indicator_of_mem h]
  · rw [if_neg h,indicator_of_notMem h,norm_zero,ENNReal.ofReal_zero]

theorem interpolationLow_mass {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}(hf:Measurable f)(r:ℝ):
    (∫⁻x,ENNReal.ofReal (‖interpolationLow f r x‖^2)∂μ)=
      ∫⁻x in {x|‖f x‖≤r},ENNReal.ofReal (‖f x‖^2)∂μ:=by
  rw [←lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  apply lintegral_congr
  intro x;unfold interpolationLow;by_cases h:r<‖f x‖
  · rw [if_pos h,indicator_of_notMem (not_le_of_gt h),norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero]
  · rw [if_neg h,indicator_of_mem (le_of_not_gt h)]

theorem interpolationHigh_mass_bound {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}(hf:Measurable f)
    {r p:ℝ}(hr:0<r)(hp:1<p):
    (∫⁻x,ENNReal.ofReal ‖interpolationHigh f r x‖∂μ)≤
      ENNReal.ofReal (r^(1-p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)∂μ):=by
  rw [interpolationHigh_mass hf,←lintegral_const_mul _ (hf.norm.pow_const p).ennreal_ofReal,
    ←lintegral_indicator (measurableSet_lt measurable_const hf.norm)]
  apply lintegral_mono
  intro x;by_cases h:r<‖f x‖
  · rw [indicator_of_mem h]
    simp only [Pi.mul_apply]
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hX:0<‖f x‖:=hr.trans h
    calc
      ‖f x‖ = ‖f x‖^(1-p)*‖f x‖^p:=by rw [←Real.rpow_add hX,show 1-p+p=1 by ring,Real.rpow_one]
      _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr h.le (by linarith)) (Real.rpow_nonneg hX.le p)
  · rw [indicator_of_notMem h];exact zero_le

theorem interpolationLow_mass_bound {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}(hf:Measurable f)
    {r p:ℝ}(hr:0<r)(hp:1<p)(hp2:p<2):
    (∫⁻x,ENNReal.ofReal (‖interpolationLow f r x‖^2)∂μ)≤
      ENNReal.ofReal (r^(2-p))*(∫⁻x,ENNReal.ofReal (‖f x‖^p)∂μ):=by
  rw [interpolationLow_mass hf,←lintegral_const_mul _ (hf.norm.pow_const p).ennreal_ofReal,
    ←lintegral_indicator (measurableSet_le hf.norm measurable_const)]
  apply lintegral_mono
  intro x;by_cases h:‖f x‖≤r
  · rw [indicator_of_mem h]
    simp only [Pi.mul_apply]
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hX:‖f x‖=0
    · rw [hX,zero_pow (by norm_num:2≠0),Real.zero_rpow (by linarith:p≠0),mul_zero]
    · have hx:0<‖f x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hX)
      calc
        ‖f x‖^2=‖f x‖^(2-p)*‖f x‖^p:=by rw [←Real.rpow_add hx,show 2-p+p=2 by ring,Real.rpow_two]
        _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le h (by linarith)) (Real.rpow_nonneg hx.le p)
  · rw [indicator_of_notMem h];exact zero_le
end
end R604
