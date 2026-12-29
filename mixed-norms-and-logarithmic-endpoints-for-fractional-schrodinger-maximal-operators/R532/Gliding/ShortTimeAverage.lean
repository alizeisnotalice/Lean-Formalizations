module
public import R532.Gliding.ShortTimeOperator
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section

theorem shortTimeAverage_cos_integral {T freq:ℝ}(hT:0<T)(hfreq:0<freq):
    (∫t in T/2..T,1-Real.cos (t*freq))=T/2-(Real.sin (T*freq)-Real.sin ((T/2)*freq))/freq:=by
  have hC:Continuous (fun t:ℝ=>Real.cos (t*freq)):=by fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
  have H:(∫t in T/2..T,Real.cos (t*freq))=(Real.sin (T*freq)-Real.sin ((T/2)*freq))/freq:=by
    let F:=fun t:ℝ=>Real.sin (t*freq)/freq
    have hD:∀x∈uIcc (T/2) T,HasDerivAt F (Real.cos (x*freq)) x:=by
      intro x hx
      have H:=((Real.hasDerivAt_sin (x*freq)).comp x ((hasDerivAt_id x).mul_const freq)).div_const freq
      convert H using 1
      · rfl
      · simp only [id_eq,one_mul];field_simp [hfreq.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC.intervalIntegrable _ _)]
    unfold F;ring
  rw [H,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

theorem shortTimeAverage_cos_nonneg {T freq:ℝ}(hT:0<T):
    0≤∫t in T/2..T,1-Real.cos (t*freq):=by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro t ht
  linarith [Real.cos_le_one (t*freq)]

theorem shortTimeAverage_cos_lower {T freq:ℝ}(hT:0<T)(hfreq:0<freq)(h:8≤T*freq):
    T/4≤∫t in T/2..T,1-Real.cos (t*freq):=by
  rw [shortTimeAverage_cos_integral hT hfreq]
  have H:Real.sin (T*freq)-Real.sin ((T/2)*freq)≤2:=by linarith [Real.sin_le_one (T*freq),Real.neg_one_le_sin ((T/2)*freq)]
  have H':(Real.sin (T*freq)-Real.sin ((T/2)*freq))/freq≤2/freq:=div_le_div_of_nonneg_right H hfreq.le
  have H'':2/freq≤T/4:=(div_le_iff₀ hfreq).mpr (by nlinarith only [h])
  linarith only [H',H'']

end
end R532
