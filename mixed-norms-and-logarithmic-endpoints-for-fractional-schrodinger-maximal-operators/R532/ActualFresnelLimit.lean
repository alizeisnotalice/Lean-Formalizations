module
public import R532.ActualFresnelTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualFresnelConstant:ℂ:=(Real.sqrt Real.pi:ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)

theorem actualFresnelConstant_gaussian:
    ((Real.pi:ℂ)/Complex.I)^(1/2:ℂ)=actualFresnelConstant:=by
  unfold actualFresnelConstant
  rw [div_eq_mul_inv,Complex.inv_I,Complex.ofReal_mul_cpow Real.pi_pos.le,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I]
  have hR:((Real.pi:ℂ)^(1/2:ℂ))=(Real.sqrt Real.pi:ℂ):=by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←Complex.ofReal_cpow Real.pi_pos.le,Real.sqrt_eq_rpow]
  rw [hR]
  congr 2
  ring

def actualFresnelEps (n:ℕ):ℝ:=1/((n:ℝ)+1)

theorem actualFresnelEps_pos (n:ℕ):0<actualFresnelEps n:=by unfold actualFresnelEps;positivity

theorem actualFresnelEps_tendsto:Tendsto actualFresnelEps atTop (𝓝 0):=by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem actualFresnelDamped_tendsto (x:ℝ):
    Tendsto (fun n=>actualFresnelDamped (actualFresnelEps n) x) atTop (𝓝 (actualFresnel x)):=by
  have H:Continuous (fun ε:ℝ=>actualFresnelDamped ε x):=by unfold actualFresnelDamped;fun_prop
  exact H.continuousAt.tendsto.comp actualFresnelEps_tendsto

theorem actualFresnelDamped_local_limit {R:ℝ}(hR:0<R):
    Tendsto (fun n=>∫x in -R..R,actualFresnelDamped (actualFresnelEps n) x) atTop
      (𝓝 (∫x in -R..R,actualFresnel x)):=by
  let ν:=volume.restrict (Ioc (-R) R)
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  have hLe: -R≤R:=by linarith
  simp_rw [intervalIntegral.integral_of_le hLe]
  apply tendsto_integral_of_dominated_convergence (fun x:ℝ=>1)
  · intro n
    have H:Continuous (actualFresnelDamped (actualFresnelEps n)):=by unfold actualFresnelDamped;fun_prop
    exact H.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (actualFresnelDamped_norm (actualFresnelEps_pos n).le)
  · exact ae_of_all _ actualFresnelDamped_tendsto

theorem actualFresnelDamped_global_limit:
    Tendsto (fun n=>∫x:ℝ,actualFresnelDamped (actualFresnelEps n) x) atTop (𝓝 actualFresnelConstant):=by
  have hG(n:ℕ):∫x:ℝ,actualFresnelDamped (actualFresnelEps n) x=
      ((Real.pi:ℂ)/((actualFresnelEps n:ℂ)+Complex.I))^(1/2:ℂ):=
    integral_gaussian_complex (by simpa using actualFresnelEps_pos n)
  simp_rw [hG]
  rw [←actualFresnelConstant_gaussian]
  have hE:Tendsto (fun n=>(actualFresnelEps n:ℂ)+Complex.I) atTop (𝓝 Complex.I):=by
    have H:=((Complex.continuous_ofReal.tendsto 0).comp actualFresnelEps_tendsto).add (tendsto_const_nhds (x:=Complex.I))
    simpa using H
  have hDiv:=tendsto_const_nhds.div hE Complex.I_ne_zero (a:=(Real.pi:ℂ))
  have hSlit:(Real.pi:ℂ)/Complex.I∈Complex.slitPlane:=by
    rw [div_eq_mul_inv,Complex.inv_I,Complex.mem_slitPlane_iff]
    right
    simp [Complex.mul_im,Real.pi_ne_zero]
  exact (continuousAt_cpow_const hSlit (b:=1/2)).tendsto.comp hDiv

/-- Exact undamped Fresnel integral by controlled Gaussian damping.
The fact that the undamped integrand is not absolutely integrable is
respected: the result is an actual symmetric improper integral. -/
theorem actualFresnel_symmetric_error {R:ℝ}(hR:0<R):
    ‖actualFresnelConstant-(∫x in -R..R,actualFresnel x)‖≤4/R:=by
  have H: Tendsto (fun n=>(∫x:ℝ,actualFresnelDamped (actualFresnelEps n) x)-
    (∫x in -R..R,actualFresnelDamped (actualFresnelEps n) x)) atTop
      (𝓝 (actualFresnelConstant-(∫x in -R..R,actualFresnel x))):=
    actualFresnelDamped_global_limit.sub (actualFresnelDamped_local_limit hR)
  exact le_of_tendsto H.norm (Eventually.of_forall (fun n=>actualFresnelDamped_full_tail (actualFresnelEps_pos n) hR))

theorem actualFresnel_symmetric_limit:
    Tendsto (fun R:ℝ=>∫x in -R..R,actualFresnel x) atTop (𝓝 actualFresnelConstant):=by
  rw [Metric.tendsto_atTop]
  intro e he
  refine ⟨max 1 (5/e),fun R hR=>?_⟩
  have hR0:0<R:=zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  rw [dist_comm,dist_eq_norm]
  refine (actualFresnel_symmetric_error hR0).trans_lt ?_
  apply (div_lt_iff₀ hR0).2
  have H:5≤e*R:=by
    have h:= (div_le_iff₀ he).mp ((le_max_right (1:ℝ) (5/e)).trans hR)
    simpa [mul_comm] using h
  linarith

end
end R532
