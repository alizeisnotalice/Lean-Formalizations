module
public import R604.ActualSmoothCutoff
public import R604.ActualHilbertEnvelope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric Real
open scoped ENNReal ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000

def compactHilbertSine (x:ℝ):ℝ:=2*∫t in (0:ℝ)..3,wideCutoffBump t*Real.sin (2*Real.pi*x*t)

theorem wideCutoff_at_zero:wideCutoffBump 0=1:=by
  exact wideCutoffBump.one_of_mem_closedBall (by norm_num [wideCutoffBump])
theorem wideCutoff_at_three:wideCutoffBump 3=0:=by
  exact wideCutoffBump.zero_of_le_dist (by norm_num [wideCutoffBump,Real.dist_eq])
theorem wideCutoff_deriv_zero:deriv wideCutoffBump 0=0:=by
  have h:wideCutoffBump =ᶠ[𝓝 (0:ℝ)] fun _=>1:=by
    filter_upwards [Ioo_mem_nhds (show -1<(0:ℝ) by norm_num) (show (0:ℝ)<1 by norm_num)] with t ht
    exact wideCutoffBump.one_of_mem_closedBall (by
      change dist t 0≤(1:ℝ);rw [Real.dist_eq,sub_zero,abs_le];exact ⟨ht.1.le,ht.2.le⟩)
  rw [Filter.EventuallyEq.deriv_eq h,deriv_const]
theorem wideCutoff_deriv_three:deriv wideCutoffBump 3=0:=by
  have h:wideCutoffBump =ᶠ[𝓝 (3:ℝ)] fun _=>0:=by
    filter_upwards [Ioi_mem_nhds (show (2:ℝ)<3 by norm_num)] with t ht
    have ht':2<t:=ht
    exact wideCutoffBump.zero_of_le_dist (by
      change (2:ℝ)≤dist t 0;rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith [ht'])];exact ht'.le)
  rw [Filter.EventuallyEq.deriv_eq h,deriv_const]

theorem wideCutoff_C2:ContDiff ℝ 2 (wideCutoffBump:ℝ→ℝ):=wideCutoffBump.contDiff
theorem wideCutoff_deriv_C1:ContDiff ℝ 1 (deriv wideCutoffBump):=wideCutoff_C2.deriv'
theorem wideCutoff_first_continuous:Continuous (deriv wideCutoffBump):=wideCutoff_deriv_C1.continuous

theorem wideCutoff_second_continuous:Continuous (deriv (deriv wideCutoffBump)):=by
  exact wideCutoff_deriv_C1.continuous_deriv (by norm_num)

theorem wideCutoff_sine_IBP (w:ℝ)(hw:w≠0):
    (∫t in (0:ℝ)..3,wideCutoffBump t*Real.sin (w*t))=
      w⁻¹+w⁻¹*(∫t in (0:ℝ)..3,deriv wideCutoffBump t*Real.cos (w*t)):=by
  let V:=fun t:ℝ=>-Real.cos (w*t)/w
  have hV:∀t,HasDerivAt V (Real.sin (w*t)) t:=by
    intro t
    convert (((Real.hasDerivAt_cos (w*t)).comp t ((hasDerivAt_id t).const_mul w)).neg.div_const w) using 1
    · rfl
    · field_simp [hw] <;> ring
  have h:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u:=wideCutoffBump) (v:=V)
    (u':=deriv wideCutoffBump) (v':=fun t=>Real.sin (w*t)) (a:=0) (b:=3)
    wideCutoffBump.continuous.continuousOn (by unfold V;fun_prop)
    (fun t _=>(wideCutoff_C2.differentiable (by norm_num) t).hasDerivAt)
    (fun t _=>hV t) (wideCutoff_first_continuous.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t:ℝ=>Real.sin (w*t))).intervalIntegrable _ _)
  unfold V at h
  rw [h,wideCutoff_at_three,wideCutoff_at_zero]
  simp only [zero_mul,mul_zero,Real.cos_zero,one_mul,neg_div]
  have hEq:(fun t:ℝ=>deriv wideCutoffBump t*(-(Real.cos (w*t)/w)))=
      fun t=>-(deriv wideCutoffBump t*Real.cos (w*t)*w⁻¹):=by funext t;rw [div_eq_mul_inv];ring
  rw [hEq]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_mul_const]
  ring

theorem wideCutoff_cos_IBP (w:ℝ)(hw:w≠0):
    (∫t in (0:ℝ)..3,deriv wideCutoffBump t*Real.cos (w*t))=
      -w⁻¹*(∫t in (0:ℝ)..3,deriv (deriv wideCutoffBump) t*Real.sin (w*t)):=by
  let V:=fun t:ℝ=>Real.sin (w*t)/w
  have hV:∀t,HasDerivAt V (Real.cos (w*t)) t:=by
    intro t
    convert (((Real.hasDerivAt_sin (w*t)).comp t ((hasDerivAt_id t).const_mul w)).div_const w) using 1
    · rfl
    · field_simp [hw] <;> ring
  have h:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=deriv wideCutoffBump) (v:=V) (u':=deriv (deriv wideCutoffBump)) (v':=fun t=>Real.cos (w*t)) (a:=0) (b:=3)
    wideCutoff_first_continuous.continuousOn (by unfold V;fun_prop)
    (fun t _=>(wideCutoff_deriv_C1.differentiable (by norm_num) t).hasDerivAt)
    (fun t _=>hV t) (wideCutoff_second_continuous.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t:ℝ=>Real.cos (w*t))).intervalIntegrable _ _)
  unfold V at h
  rw [h,wideCutoff_deriv_zero,wideCutoff_deriv_three]
  simp only [zero_mul,sub_zero,zero_sub]
  have hEq:(fun t:ℝ=>deriv (deriv wideCutoffBump) t*(Real.sin (w*t)/w))=
      fun t=>deriv (deriv wideCutoffBump) t*Real.sin (w*t)*w⁻¹:=by funext t;rw [div_eq_mul_inv];ring
  rw [hEq]
  rw [intervalIntegral.integral_mul_const]
  ring

theorem compactHilbertSine_asymptotic (x:ℝ)(hx:x≠0):
    compactHilbertSine x-(Real.pi*x)⁻¹=
      -2*(2*Real.pi*x)⁻¹^2*(∫t in (0:ℝ)..3,deriv (deriv wideCutoffBump) t*Real.sin (2*Real.pi*x*t)):=by
  unfold compactHilbertSine
  have hw:2*Real.pi*x≠0:=mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hx
  rw [wideCutoff_sine_IBP _ hw,wideCutoff_cos_IBP _ hw]
  have h:2*(2*Real.pi*x)⁻¹=(Real.pi*x)⁻¹:=by field_simp [hw,Real.pi_ne_zero,hx]
  rw [←h]
  ring

end
end R604
