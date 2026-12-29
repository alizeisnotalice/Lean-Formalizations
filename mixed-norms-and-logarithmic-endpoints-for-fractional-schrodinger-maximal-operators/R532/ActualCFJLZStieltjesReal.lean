module
public import R532.ActualCFJLZRecordSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Interval

/-- Stieltjes integration for a merely L¹ frequency integrand and a
smooth real multiplier, via genuine absolutely continuous primitives.
No differentiability of the Fourier density is assumed. -/
theorem stieltjes_real_bound {a b A:ℝ}(hab:a ≤ b)(hA:0 ≤ A)(f m:ℝ → ℝ)
    (hf:IntervalIntegrable f volume a b)(hm:ContDiff ℝ 1 m)(hmb:m b=0)
    (hP:∀x∈Icc a b,|∫t in a..x,f t| ≤ A):
    |∫t in a..b,m t*f t| ≤ A*(∫t in a..b,|deriv m t|) :=by
  let P:=fun x=>∫t in a..x,f t
  have hPac:AbsolutelyContinuousOnInterval P a b:=
    hf.absolutelyContinuousOnInterval_intervalIntegral (c:=a) (by simp)
  have hmac:AbsolutelyContinuousOnInterval m a b:=hm.contDiffOn.absolutelyContinuousOnInterval
  have hEq:(∫t in a..b,m t*deriv P t)=∫t in a..b,m t*f t:=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx hx'
    have HH:HasDerivAt P (f x) x:=hx (uIoc_subset_uIcc hx') a (by simp)
    rw [HH.deriv]
  have hIBP:=hmac.integral_mul_deriv_eq_deriv_mul hPac
  rw [hEq,hmb,zero_mul,show P a=0 by simp [P],mul_zero,sub_zero,zero_sub] at hIBP
  rw [hIBP,abs_neg]
  have hInt:IntervalIntegrable (fun t=>deriv m t*P t) volume a b:=
    hmac.intervalIntegrable_deriv.mul_continuousOn hPac.continuousOn
  have hInt2:IntervalIntegrable (fun t=>A*|deriv m t|) volume a b:=
    hmac.intervalIntegrable_deriv.abs.const_mul _
  calc
    _ ≤ ∫t in a..b,|deriv m t*P t|:=intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫t in a..b,A*|deriv m t|:=by
      apply intervalIntegral.integral_mono_on hab hInt.abs hInt2
      intro x hx
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hP x hx) (abs_nonneg _)
    _=_:=intervalIntegral.integral_const_mul _ _

end R532.CFJLZSelection
