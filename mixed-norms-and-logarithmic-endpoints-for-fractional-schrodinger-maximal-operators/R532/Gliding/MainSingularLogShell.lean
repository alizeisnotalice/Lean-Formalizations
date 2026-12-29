module
public import R532.Gliding.ShortTimeLiteralNorms

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def mainSingularCriticalModel (z:ℝ):ℝ:=1/(z*Real.log (1/z))

theorem mainSingularCriticalModel_deriv {z:ℝ}(hz:0<z)(hz1:z<1):
    HasDerivAt (fun z:ℝ=>-Real.log (Real.log (1/z))) (mainSingularCriticalModel z) z:=by
  have hL:0<Real.log (1/z):=Real.log_pos ((lt_div_iff₀ hz).2 (by simpa using hz1))
  have H:HasDerivAt (fun x:ℝ=>Real.log (1/x)) (-1/z) z:=by
    have H':=(((hasDerivAt_id z).inv hz.ne').log (inv_ne_zero hz.ne'))
    convert H' using 1
    · funext x;simp [one_div]
    · simp only [id_eq,Pi.inv_apply];field_simp <;> ring
  have HH:HasDerivAt (fun z:ℝ=>-Real.log (Real.log (1/z))) (-((-1/z)/Real.log (1/z))) z:=(H.log hL.ne').neg
  convert HH using 1
  unfold mainSingularCriticalModel
  field_simp [hz.ne',hL.ne']

theorem mainSingularCriticalModel_shell {r R:ℝ}(hr:0<r)(hrR:r≤R)(hR:R<1):
    IntegrableOn mainSingularCriticalModel (Ioc r R) ∧
      (∫ z in Ioc r R,mainSingularCriticalModel z)=Real.log (Real.log (1/r))-Real.log (Real.log (1/R)):=by
  have hC:ContinuousOn mainSingularCriticalModel (Icc r R):=by
    unfold mainSingularCriticalModel
    have H:ContinuousOn (fun z:ℝ=>1/z) (Icc r R):=continuousOn_const.div continuousOn_id (fun z hz=>(hr.trans_le hz.1).ne')
    have HL:ContinuousOn (fun z:ℝ=>Real.log (1/z)) (Icc r R):=H.log (fun z hz=>(div_pos zero_lt_one (hr.trans_le hz.1)).ne')
    exact continuousOn_const.div (continuousOn_id.mul HL) (fun z hz=>mul_ne_zero (hr.trans_le hz.1).ne'
      (Real.log_pos ((lt_div_iff₀ (hr.trans_le hz.1)).mpr (by linarith [hz.2]))).ne')
  refine ⟨hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [←intervalIntegral.integral_of_le hrR]
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun z:ℝ=>-Real.log (Real.log (1/z)))
    (f':=mainSingularCriticalModel) (a:=r) (b:=R) (fun z hz=>by
      rw [uIcc_of_le hrR] at hz
      exact mainSingularCriticalModel_deriv (hr.trans_le hz.1) (hz.2.trans_lt hR))
    (hC.intervalIntegrable_of_Icc hrR)
  rw [H]
  ring

theorem mainSingularCriticalModel_shell_large {R:ℝ}(hR:0<R)(hR1:R<1)(M:ℝ)(hM:0<M):
    ∃r:ℝ,0<r ∧ r<R ∧ M≤(∫ z in Ioc r R,mainSingularCriticalModel z):=by
  let r:=Real.exp (-Real.exp (M+Real.log (Real.log (1/R))))
  have hr:0<r:=Real.exp_pos _
  have hL:0<Real.log (1/R):=Real.log_pos ((lt_div_iff₀ hR).2 (by simpa using hR1))
  have hExp:Real.log (1/R)<Real.exp (M+Real.log (Real.log (1/R))):=by
    rw [Real.exp_add,Real.exp_log hL]
    exact lt_mul_of_one_lt_left hL (Real.one_lt_exp_iff.mpr hM)
  have hrR:r<R:=by
    have H:-Real.exp (M+Real.log (Real.log (1/R)))<Real.log R:=by
      rw [one_div,Real.log_inv] at hExp ⊢
      linarith
    exact (Real.exp_lt_exp.mpr H).trans_eq (Real.exp_log hR)
  refine ⟨r,hr,hrR,?_⟩
  rw [(mainSingularCriticalModel_shell hr hrR.le hR1).2]
  have H:Real.log (Real.log (1/r))=M+Real.log (Real.log (1/R)):=by
    unfold r
    rw [one_div,Real.log_inv,Real.log_exp,neg_neg,Real.log_exp]
  rw [H]
  linarith

theorem mainSingularDensity_compare {β z:ℝ}(hβ:β≤1)(hz:0<z)(hN:Real.exp 1≤1/z):
    (1/(1+Real.log (Real.exp 1+2)))*mainSingularCriticalModel z≤shortSmallLogDensity β z:=by
  let C:=1+Real.log (Real.exp 1+2)
  have hC:1≤C:=by unfold C;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  have hL:1≤Real.log (1/z):=(Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) hN)
  have hL₀:0<Real.log (1/z):=zero_lt_one.trans_le hL
  obtain ⟨_,hComp⟩:=glideLogLevel_one_bounds ((Real.one_le_exp (by norm_num)).trans hN)
  have hComp':actualLogLevel 1 (1/z)≤C*Real.log (1/z):=by
    have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    unfold C;nlinarith only [hComp,mul_le_mul_of_nonneg_left hL H]
  have hD:0<actualLogLevel 1 (1/z):=actualLogLevel_pos 1 _
  have h1:1/(C*Real.log (1/z))≤(actualLogLevel 1 (1/z))⁻¹:=by
    simpa only [one_div] using one_div_le_one_div_of_le hD hComp'
  have h2:(actualLogLevel 1 (1/z))⁻¹≤(actualLogLevel 1 (1/z))^(-β):=by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (actualLogLevel_ge_one 1 _) (by linarith)
  change 1/C*mainSingularCriticalModel z≤shortSmallLogDensity β z
  calc
    _=z⁻¹*(1/(C*Real.log (1/z))):=by unfold mainSingularCriticalModel;field_simp [hz.ne',hL₀.ne',show C≠0 by positivity]
    _≤_:=mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hz.le)

/-- At exponent bγ≤1 the true critical kernel density has arbitrarily large
mass already on compact shells avoiding the singular point. -/
theorem mainSingularDensity_shell_large {β R:ℝ}(hβ:β≤1)(hR:0<R)(hN:Real.exp 1≤1/R)(M:ℝ)(hM:0<M):
    ∃r:ℝ,0<r ∧ r<R ∧ ENNReal.ofReal M≤(∫⁻ z in Ioc r R,ENNReal.ofReal (shortSmallLogDensity β z)):=by
  let C:=1+Real.log (Real.exp 1+2)
  have hC:0<C:=by unfold C;have H:0≤Real.log (Real.exp 1+2):=Real.log_nonneg (by linarith [Real.exp_pos 1]);linarith
  have hR1:R<1:=by
    have H:1<1/R:=(Real.one_lt_exp_iff.mpr (by norm_num:0<(1:ℝ))).trans_le hN
    linarith only [(lt_div_iff₀ hR).mp H]
  obtain ⟨r,hr,hrR,hMass⟩:=mainSingularCriticalModel_shell_large hR hR1 (C*M) (mul_pos hC hM)
  obtain ⟨hI,_⟩:=mainSingularCriticalModel_shell hr hrR.le hR1
  have hJ:IntegrableOn (fun z=>1/C*mainSingularCriticalModel z) (Ioc r R):=hI.const_mul _
  have hPos:∀ᵐ z∂volume.restrict (Ioc r R),0≤1/C*mainSingularCriticalModel z:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    unfold mainSingularCriticalModel
    have hz0:=hr.trans hz.1
    have hL:0<Real.log (1/z):=Real.log_pos ((lt_div_iff₀ hz0).mpr (by linarith [hz.2]))
    exact mul_nonneg (one_div_pos.mpr hC).le (one_div_pos.mpr (mul_pos hz0 hL)).le
  refine ⟨r,hr,hrR,?_⟩
  calc
    _≤ENNReal.ofReal (∫z in Ioc r R,1/C*mainSingularCriticalModel z):=by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      have HH:M≤(∫ z in Ioc r R,mainSingularCriticalModel z)/C:=(le_div_iff₀ hC).mpr (by simpa only [mul_comm M C] using hMass)
      exact HH.trans_eq (by ring)
    _=(∫⁻ z in Ioc r R,ENNReal.ofReal (1/C*mainSingularCriticalModel z)):=ofReal_integral_eq_lintegral_ofReal hJ hPos
    _≤_:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
      exact ENNReal.ofReal_le_ofReal (mainSingularDensity_compare hβ (hr.trans hz.1) (hN.trans (one_div_le_one_div_of_le (hr.trans hz.1) hz.2)))

end
end R532
