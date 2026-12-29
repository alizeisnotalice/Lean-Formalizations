module
public import R532.ActualBlowupNearLogFinal
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_radial_power_integral {p R:ℝ}(hp:0<p)(hR:0<R):
    IntegrableOn (fun r:ℝ=>r^(p-1)) (Ioc 0 R) ∧
      (∫r in Ioc (0:ℝ) R,r^(p-1))=R^p/p:=by
  have H:=intervalIntegral.intervalIntegrable_rpow' (r:=p-1) (a:=0) (b:=R) (by linarith : -1<p-1)
  refine ⟨H.1,?_⟩
  rw [←intervalIntegral.integral_of_le hR.le,integral_rpow (Or.inl (by linarith)),
    show p-1+1=p by ring,Real.zero_rpow hp.ne',sub_zero]

/-- Exact logarithmic radial integral, via the genuine substitution
u=-log r in the real integral on (0,R). -/
theorem actualBlowup_radial_log_integral {ε R:ℝ}(hε:0<ε)(hR:0<R)(hR1:R<1):
    IntegrableOn (fun r:ℝ=>r⁻¹*(Real.log (1/r))^(-1-ε)) (Ioc 0 R) ∧
      (∫r in Ioc (0:ℝ) R,r⁻¹*(Real.log (1/r))^(-1-ε))=(Real.log (1/R))^(-ε)/ε:=by
  let g:=fun u:ℝ=>u^(-1-ε)
  let f:=fun r:ℝ=> -Real.log r
  let S:=Ioo (0:ℝ) R
  have hU:0<Real.log (1/R):=Real.log_pos ((one_lt_div hR).2 (by simpa using hR1))
  have hS:MeasurableSet S:=measurableSet_Ioo
  have hF:∀r∈S,HasDerivWithinAt f (-r⁻¹) S r:=fun r hr=>((Real.hasDerivAt_log hr.1.ne').neg).hasDerivWithinAt
  have hInj:InjOn f S:=by
    intro x hx y hy hxy
    have he:Real.log x=Real.log y:=neg_injective hxy
    exact Real.strictMonoOn_log.injOn hx.1 hy.1 he
  have hImage:f '' S=Ioi (Real.log (1/R)):=by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      change Real.log (1/R)< -Real.log r
      rw [one_div,Real.log_inv,neg_lt_neg_iff]
      exact Real.log_lt_log hr.1 hr.2
    · intro hu
      have hR':Real.exp (-u)<R:=by
        rw [←Real.exp_log hR]
        apply Real.exp_lt_exp.mpr
        change Real.log (1/R)<u at hu
        rw [one_div,Real.log_inv] at hu
        linarith
      exact ⟨Real.exp (-u),⟨Real.exp_pos _,hR'⟩,by simp [f]⟩
  have hEq(r:ℝ)(hr:r∈S): |-r⁻¹| • g (f r)=r⁻¹*(Real.log (1/r))^(-1-ε):=by
    simp only [g,f,abs_neg,abs_of_nonneg (inv_nonneg.mpr hr.1.le),smul_eq_mul,one_div,Real.log_inv]
  have hI:IntegrableOn g (Ioi (Real.log (1/R))):=
    integrableOn_Ioi_rpow_of_lt (by linarith) hU
  have hI':IntegrableOn (fun r:ℝ=>|-r⁻¹| • g (f r)) S:=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul hS hF hInj g).mp (by rwa [hImage])
  have hI'':IntegrableOn (fun r:ℝ=>r⁻¹*(Real.log (1/r))^(-1-ε)) S:=by
    apply hI'.congr_fun (fun r hr=>hEq r hr) hS
  refine ⟨?_,?_⟩
  · unfold IntegrableOn S at hI''
    unfold IntegrableOn
    rwa [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · rw [integral_Ioc_eq_integral_Ioo]
    change (∫r in S,r⁻¹*(Real.log (1/r))^(-1-ε))=_
    rw [←setIntegral_congr_fun hS hEq,←integral_image_eq_integral_abs_deriv_smul hS hF hInj g,hImage]
    unfold g
    rw [integral_Ioi_rpow_of_lt (by linarith : -1-ε< -1) hU,
      show -1-ε+1= -ε by ring,div_neg,neg_div,neg_neg]

theorem actualBlowup_powerProfile_integral {α ε R:ℝ}(hα:0<α)(hα1:α<1)(hε:0<ε)(hR:0<R):
    IntegrableOn (actualBlowupPowerProfile α ε) (Ioc 0 R) ∧
      ε*(∫r in Ioc (0:ℝ) R,actualBlowupPowerProfile α ε r)=
      actualBlowupCoefficient α *(1-α)*α^(-ε/(1-α))*R^(ε/(1-α)):=by
  have he:0<ε/(1-α):=div_pos hε (sub_pos.mpr hα1)
  obtain ⟨hI,hEq⟩:=actualBlowup_radial_power_integral he hR
  rw [show ε/(1-α)-1= -1+ε/(1-α) by ring] at hI hEq
  unfold actualBlowupPowerProfile
  refine ⟨hI.const_mul _,?_⟩
  rw [integral_const_mul,hEq]
  field_simp [hε.ne',(sub_pos.mpr hα1).ne'] <;> ring

theorem actualBlowup_logProfile_integral {α ε R:ℝ}(hα:0<α)(hα1:α<1)(hε:0<ε)(hR:0<R)(hR1:R<1):
    IntegrableOn (actualBlowupLogProfile α ε) (Ioc 0 R) ∧
      ε*(∫r in Ioc (0:ℝ) R,actualBlowupLogProfile α ε r)=
      actualBlowupCoefficient α*(1-α)^(1+ε)*(Real.log (1/R))^(-ε):=by
  obtain ⟨hI,hEq⟩:=actualBlowup_radial_log_integral hε hR hR1
  have hE:actualBlowupLogProfile α ε =
      fun r=>actualBlowupCoefficient α*(1-α)^(1+ε)*(r⁻¹*(Real.log (1/r))^(-1-ε)):=by
    funext r
    unfold actualBlowupLogProfile
    ring
  rw [hE]
  refine ⟨hI.const_mul _,?_⟩
  rw [integral_const_mul,hEq]
  field_simp [hε.ne']

end
end R532
