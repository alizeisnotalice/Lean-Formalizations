module
public import R532.ActualBilinearSimplePath

@[expose] public section
namespace R532.Bilinear
open Complex Set Filter MeasureTheory Finset
open scoped Topology Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)

theorem bilinear_lp_norm {r:ℝ}(hr:0<r)(f:Ω→ℂ)(hf:MemLp f (ENNReal.ofReal r) μ):
    ‖hf.toLp f‖=(∫x,‖f x‖^r ∂μ)^(1/r):=by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by simp [hr]) (by simp),
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity),one_div]

theorem interpSimplePath_integral (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ){p:ℝ}(hp:0<p)
    (z:ℂ)(hz:0≤z.re∧z.re≤1)(r:ℝ)(hR:p*((1-z.re)/2+z.re/3)*r=p):
    (∫x,‖interpSimplePath μ f hf p z x‖^r ∂μ)=∫x,‖f x‖^p ∂μ:=by
  apply integral_congr_ae
  filter_upwards [interpSimplePath_ae μ f hf p z] with x hx
  rw [hx,interpCoeff_norm hp _ _ hz,←Real.rpow_mul (norm_nonneg _),hR]

theorem interpSimplePath_boundary2 (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ){p:ℝ}(hp:0<p)
    (z:ℂ)(hz:z.re=0):
    ‖interpSimplePath μ f hf p z‖=(∫x,‖f x‖^p ∂μ)^(1/2:ℝ):=by
  let a:=interpSimplePath μ f hf p z
  change ‖a‖=_
  rw [Lp.norm_def, (Lp.memLp a).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  change (∫x,‖a x‖^(2:ℝ) ∂μ)^(1/2:ℝ)=_
  exact congrArg (fun t:ℝ=>t^(1/2:ℝ)) (interpSimplePath_integral μ f hf hp z (by simp [hz]) 2 (by rw [hz]; ring))

theorem interpSimplePath_boundary3 (f:SimpleFunc Ω ℂ)(hf:MemLp f 2 μ){p:ℝ}(hp:0<p)
    (z:ℂ)(hz:z.re=1):
    (∫x,‖interpSimplePath μ f hf p z x‖^(3:ℝ) ∂μ)^(1/3:ℝ)=(∫x,‖f x‖^p ∂μ)^(1/3:ℝ):=by
  exact congrArg (fun t:ℝ=>t^(1/3:ℝ)) (interpSimplePath_integral μ f hf hp z (by simp [hz]) 3 (by rw [hz]; ring))

end
end R532.Bilinear
