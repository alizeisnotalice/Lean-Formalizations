module
public import R532.Gliding.ShortTimeAveragedLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem shortAverage_swap {α:ℝ}(hα:0<α)(T:ℝ){a:ℝ→ℂ}(ha:Integrable a)(hm:Measurable a):
    (∫u:ℝ,(shortTimeBump u:ℂ)*(∫ξ:ℝ,a ξ*actualPhaseExp (fun u=>T*|ξ|^α*u) u))=
      ∫ξ:ℝ,a ξ*shortAveragePhase (T*|ξ|^α):=by
  let w:=fun u:ℝ=>(shortTimeBump u:ℂ)
  let F:=fun p:ℝ×ℝ=>w p.1*(a p.2*actualPhaseExp (fun u=>T*|p.2|^α*u) p.1)
  have hW:Integrable w:=Complex.ofRealCLM.integrable_comp shortTimeBump_integrable
  have hWM:Measurable w:=Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable
  have hPM:Continuous (fun p:ℝ×ℝ=>actualPhaseExp (fun u=>T*|p.2|^α*u) p.1):=by
    unfold actualPhaseExp
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_abs.comp continuous_snd))).mul continuous_fst)).mul continuous_const)
  have hM:Measurable F:=(hWM.comp measurable_fst).mul ((hm.comp measurable_snd).mul hPM.measurable)
  have hP:Integrable (fun p:ℝ×ℝ=>w p.1*a p.2) (volume.prod volume):=hW.mul_prod ha
  have hI:Integrable F (volume.prod volume):=hP.norm.mono' hM.aestronglyMeasurable (ae_of_all _ (fun p=>by
    change ‖F p‖≤‖w p.1*a p.2‖
    unfold F;simp only [norm_mul,actualPhaseExp_norm,mul_one];exact le_rfl))
  change (∫u,w u*(∫ξ,a ξ*actualPhaseExp (fun u=>T*|ξ|^α*u) u))=_
  simp_rw [←integral_const_mul]
  change (∫u,∫ξ,F (u,ξ))=_
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  change (∫u,w u*(a ξ*actualPhaseExp (fun u=>T*|ξ|^α*u) u))=_
  unfold shortAveragePhase
  change _=a ξ*(∫u,w u*actualPhaseExp (fun u=>T*|ξ|^α*u) u)
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun u=>by ring)

theorem shortAverage_phase_integrable {α:ℝ}(hα:0<α)(T:ℝ){a:ℝ→ℂ}(ha:Integrable a)(hm:Measurable a):
    Continuous (fun u:ℝ=>∫ξ:ℝ,a ξ*actualPhaseExp (fun u=>T*|ξ|^α*u) u):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ=>‖a ξ‖)
  · exact Eventually.of_forall (fun t=>hm.aestronglyMeasurable.mul (by
      unfold actualPhaseExp;fun_prop (disch:=positivity) : AEStronglyMeasurable (fun ξ=>actualPhaseExp (fun u=>T*|ξ|^α*u) t) volume))
  · exact Eventually.of_forall (fun t=>ae_of_all _ (fun ξ=>by rw [norm_mul,actualPhaseExp_norm,mul_one]))
  · exact ha.norm
  · exact ae_of_all _ (fun ξ=>by
      apply Continuous.continuousAt
      unfold actualPhaseExp
      fun_prop)

def shortAvgObserve (α A:ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=
  ∫u,(shortTimeBump u:ℂ)*shortDifferenceObserve α (A^(-α)*u) f x

theorem shortAvgObserve_le_maximal {α A:ℝ}(hA:0<A)(f:GlideSchwartz)(x:ℝ):
    ‖shortAvgObserve α A f x‖ₑ≤shortDifferenceMaximal α (A^(-α)) f x:=by
  unfold shortAvgObserve
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  let M:=shortDifferenceMaximal α (A^(-α)) f x
  have H:∀u:ℝ,‖(shortTimeBump u:ℂ)*shortDifferenceObserve α (A^(-α)*u) f x‖ₑ≤ENNReal.ofReal (shortTimeBump u)*M:=by
    intro u
    rw [eNorm_mul,←ofReal_norm ((shortTimeBump u:ℝ):ℂ),Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg u)]
    by_cases h:u∈Icc (1/2:ℝ) 1
    · have hu: |A^(-α)*u| ≤A^(-α):=by
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hA.le _),abs_of_nonneg (by linarith [h.1])]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hA.le _) h.2
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold M shortDifferenceMaximal
      rw [←ofReal_norm]
      exact le_iSup (fun t:{t:ℝ // |t|≤A^(-α)}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f x‖) ⟨A^(-α)*u,hu⟩
    · rw [shortTimeBump_zero h,ENNReal.ofReal_zero,zero_mul,zero_mul]
  refine (lintegral_mono H).trans_eq ?_
  have hW:Measurable (fun u:ℝ=>ENNReal.ofReal (shortTimeBump u)):=ENNReal.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable
  rw [lintegral_mul_const _ hW,
    ←ofReal_integral_eq_lintegral_ofReal shortTimeBump_integrable (ae_of_all _ shortTimeBump_nonneg),shortTimeBump_mass,ENNReal.ofReal_one,one_mul]

end
end R532
