module
public import R532.ActualLogWeightPotter
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualGammaLaplaceIntegrand (r:ℝ)(b:ℂ)(x:ℝ):ℂ:=
  (x^r:ℝ)*Complex.exp (-b*(x:ℂ))

def actualGammaLaplace (r:ℝ)(b:ℂ):ℂ:=
  ∫x in Ioi (0:ℝ),actualGammaLaplaceIntegrand r b x

theorem actualGammaLaplaceIntegrand_measurable (r:ℝ)(b:ℂ):
    Measurable (actualGammaLaplaceIntegrand r b):=by
  unfold actualGammaLaplaceIntegrand
  fun_prop

theorem actualGammaLaplaceIntegrand_norm (r:ℝ)(b:ℂ){x:ℝ}(hx:0<x):
    ‖actualGammaLaplaceIntegrand r b x‖=x^r*Real.exp (-b.re*x):=by
  unfold actualGammaLaplaceIntegrand
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _),Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

theorem actualGammaLaplaceIntegrand_integrable {r:ℝ}(hr: -1<r){b:ℂ}(hb:0<b.re):
    IntegrableOn (actualGammaLaplaceIntegrand r b) (Ioi 0):=by
  have H:IntegrableOn (fun x:ℝ=>x^r*Real.exp (-b.re*x)) (Ioi 0):=by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hr (show (0:ℝ)<1 by norm_num) hb
  refine H.mono' (actualGammaLaplaceIntegrand_measurable r b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  exact (actualGammaLaplaceIntegrand_norm r b hx).le

theorem actualGammaLaplaceIntegrand_hasDeriv (r x:ℝ)(b:ℂ):
    HasDerivAt (fun c=>actualGammaLaplaceIntegrand r c x)
      (-(x:ℂ)*actualGammaLaplaceIntegrand r b x) b:=by
  unfold actualGammaLaplaceIntegrand
  have H:=(((hasDerivAt_id b).neg.mul_const (x:ℂ)).cexp.const_mul ((x^r:ℝ):ℂ))
  convert H using 1
  · funext y
    simp only [Pi.neg_apply,id_eq]
  · simp only [Pi.neg_apply,id_eq]
    ring

theorem actualGammaLaplace_differentiableAt {r:ℝ}(hr: -1<r){b:ℂ}(hb:0<b.re):
    DifferentiableAt ℂ (actualGammaLaplace r) b:=by
  let U: Set ℂ:={c|b.re/2<c.re}
  let ν:=volume.restrict (Ioi (0:ℝ))
  have hU:U∈𝓝 b:=by
    apply (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
    change b.re/2<b.re;linarith
  have hB:Integrable (fun x:ℝ=>x^(r+1)*Real.exp (-(b.re/2)*x)) ν:=by
    change IntegrableOn _ (Ioi (0:ℝ))
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1<r+1 by linarith) (show (0:ℝ)<1 by norm_num) (show 0<b.re/2 by positivity)
  have hF:∀ᶠ c:ℂ in 𝓝 b,AEStronglyMeasurable (actualGammaLaplaceIntegrand r c) ν:=
    Eventually.of_forall fun c=>(actualGammaLaplaceIntegrand_measurable r c).aestronglyMeasurable
  have hMeas:AEStronglyMeasurable (fun x:ℝ=>-(x:ℂ)*actualGammaLaplaceIntegrand r b x) ν:=
    (Complex.continuous_ofReal.measurable.neg.mul (actualGammaLaplaceIntegrand_measurable r b)).aestronglyMeasurable
  have hBound:∀ᵐ (x:ℝ)∂ν,∀c∈U,‖-(x:ℂ)*actualGammaLaplaceIntegrand r c x‖≤
      x^(r+1)*Real.exp (-(b.re/2)*x):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0:0<x:=hx
    intro c hc
    have hc':b.re/2<c.re:=hc
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0,
      actualGammaLaplaceIntegrand_norm r c hx0,Real.rpow_add hx0,Real.rpow_one]
    have HE:Real.exp (-c.re*x)≤Real.exp (-(b.re/2)*x):=Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hc'.le hx0.le])
    calc
      _ ≤ x*(x^r*Real.exp (-(b.re/2)*x)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left HE (Real.rpow_nonneg hx0.le _)) hx0.le
      _ = _ := by ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (F:=actualGammaLaplaceIntegrand r) (F':=fun c (x:ℝ)=>-(x:ℂ)*actualGammaLaplaceIntegrand r c x)
    hU hF (actualGammaLaplaceIntegrand_integrable hr hb) hMeas hBound hB
    (ae_of_all _ fun x c _=>actualGammaLaplaceIntegrand_hasDeriv r x c)
  exact H.2.differentiableAt

end
end R532
