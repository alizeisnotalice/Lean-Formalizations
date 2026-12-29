module
public import R532.Gliding.ShortTimeAverageSwap

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 3000000

def shortAvgCutoffKernel (χ:ℝ→ℝ)(S M α s γ A x:ℝ):ℂ:=
  (∫ξ in -(M*S)..M*S,(χ (ξ/M):ℂ)*shortAvgAmplitude α s γ A ξ*actualPhaseExp (fun ξ=>x*ξ) ξ)/(2*(Real.pi:ℂ))

theorem shortPhysicalRay_time_factor (α s γ t x ξ:ℝ):
    actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t x ξ=
      actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 0 x ξ*
        actualPhaseExp (fun u=>|ξ|^α*u) t:=by
  unfold actualFractionalPhysicalRayIntegrand actualPhaseExp
  simp only [one_mul,zero_mul,add_zero]
  rw [show ((x*ξ+t*|ξ|^α:ℝ):ℂ)*Complex.I=((x*ξ:ℝ):ℂ)*Complex.I+((|ξ|^α*t:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_add]
  ring

theorem shortAvgCutoff_swap {α:ℝ}(hα:0<α)(χ:ℝ→ℝ)(hχ:Continuous χ){S M:ℝ}(hS:0<S)(hM:0<M)
    (s γ A x:ℝ):
    (∫u,(shortTimeBump u:ℂ)*actualSmoothTruncatedKernel χ S M α s γ 0 0 (A^(-α)*u) x)=shortAvgCutoffKernel χ S M α s γ A x:=by
  let P:=Ioc (-(M*S)) (M*S)
  have hMS:-(M*S)≤M*S:=by linarith [mul_pos hM hS]
  let a:ℝ→ℂ:=P.indicator (fun ξ=>(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 0 x ξ)
  have hC:Continuous (fun ξ=>(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 0 x ξ):=
    (Complex.continuous_ofReal.comp (hχ.comp (continuous_id.div_const _))).mul (actualFractionalPhysicalRay_continuous hα 1 s γ 0 0 0 x)
  have hm:Measurable a:=hC.measurable.indicator measurableSet_Ioc
  have hI:Integrable a:=((hC.intervalIntegrable _ _).1 : IntegrableOn _ P).integrable_indicator measurableSet_Ioc
  have H(u:ℝ):actualSmoothTruncatedKernel χ S M α s γ 0 0 (A^(-α)*u) x=
    (∫ξ,a ξ*actualPhaseExp (fun u=>A^(-α)*|ξ|^α*u) u)/(2*(Real.pi:ℂ)):=by
    unfold actualSmoothTruncatedKernel
    rw [intervalIntegral.integral_of_le hMS]
    congr 1
    have H':(fun ξ=>a ξ*actualPhaseExp (fun u'=>A^(-α)*|ξ|^α*u') u)=
      P.indicator (fun ξ=>(χ (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 (A^(-α)*u) x ξ):=by
      funext ξ
      by_cases h:ξ∈P
      · unfold a
        rw [indicator_of_mem h,indicator_of_mem h,shortPhysicalRay_time_factor α s γ (A^(-α)*u) x ξ]
        unfold actualPhaseExp
        dsimp only
        rw [show |ξ|^α*(A^(-α)*u)=A^(-α)*|ξ|^α*u by ring]
        ring
      · unfold a
        rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
    rw [H',integral_indicator measurableSet_Ioc]
  simp_rw [H,←mul_div_assoc]
  rw [integral_div,shortAverage_swap hα (A^(-α)) hI hm]
  unfold shortAvgCutoffKernel
  rw [intervalIntegral.integral_of_le hMS]
  congr 1
  have H':(fun ξ=>a ξ*shortAveragePhase (A^(-α)*|ξ|^α))=
    P.indicator (fun ξ=>(χ (ξ/M):ℂ)*shortAvgAmplitude α s γ A ξ*actualPhaseExp (fun ξ=>x*ξ) ξ):=by
    funext ξ
    by_cases h:ξ∈P
    · unfold a
      rw [indicator_of_mem h,indicator_of_mem h]
      unfold actualFractionalPhysicalRayIntegrand shortAvgAmplitude actualPhaseExp
      simp only [one_mul,zero_mul,add_zero]
      ring
    · unfold a
      rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [H',integral_indicator measurableSet_Ioc]

theorem shortAvgCutoff_limit {α s:ℝ}(hα:0<α)(hs:0<s)(hs1:s<1)(γ A x:ℝ)(hA:1≤A)
    (χ:ℝ→ℝ)(hχ:Continuous χ)(hBounds:∀u,0≤χ u ∧ χ u≤1){S:ℝ}(hS:0<S)(hOne:χ 0=1)
    (hSupp:∀u:ℝ,S≤ |u|→χ u=0):
    Tendsto (fun M:ℝ=>shortAvgCutoffKernel χ S M α s γ A x) atTop (𝓝 (shortAvgKernel α s γ A x)):=by
  obtain ⟨C,hC,hB⟩:=shortAvgAmplitude_integrable hα hs hs1 γ
  have hAvg:Continuous (shortAvgAmplitude α s γ A):=by
    unfold shortAvgAmplitude
    exact (Complex.continuous_ofReal.comp
      (((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous).div
        (actualLogWeight_smooth γ 0 0).continuous (fun x=>(actualLogWeight_pos γ 0 0 x).ne'))).mul
      (shortAveragePhase_continuous.comp (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp continuous_abs)))
  let B:=fun ξ:ℝ=>shortAvgAmplitude α s γ A ξ*actualPhaseExp (fun ξ=>x*ξ) ξ
  let V:=fun M ξ:ℝ=>(χ (ξ/M):ℂ)*B ξ
  have hBC:Continuous B:=hAvg.mul (by unfold actualPhaseExp;fun_prop)
  have H:Tendsto (fun M:ℝ=>∫ξ,V M ξ) atTop (𝓝 (∫ξ,B ξ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ=>‖shortAvgAmplitude α s γ A ξ‖)
    · exact Eventually.of_forall (fun M=>((Complex.continuous_ofReal.comp (hχ.comp (continuous_id.div_const _))).mul hBC).aestronglyMeasurable)
    · exact Eventually.of_forall (fun M=>ae_of_all _ (fun ξ=>by
        unfold V B
        rw [norm_mul,norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (hBounds _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hBounds _).2))
    · exact (hB A hA).1.norm
    · exact ae_of_all _ (fun ξ=>by
        have H':Tendsto (fun M:ℝ=>ξ/M) atTop (𝓝 0):=by
          simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ξ
        have H'':=Complex.continuous_ofReal.continuousAt.tendsto.comp (hχ.continuousAt.tendsto.comp H')
        rw [hOne,Complex.ofReal_one] at H''
        simpa only [V,one_mul,Function.comp_def] using H''.mul_const (B ξ))
  unfold shortAvgKernel
  apply (H.div_const (2*(Real.pi:ℂ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  unfold shortAvgCutoffKernel
  change (∫ξ,V M ξ)/(2*(Real.pi:ℂ))=_
  congr 1
  have hSupp':Function.support (V M)⊆Ioc (-(M*S)) (M*S):=by
    intro ξ hx
    by_contra h
    have H:M*S≤ |ξ|:=by
      by_cases h':ξ≤ -(M*S)
      · rw [abs_of_nonpos (by linarith [mul_pos hM hS])];linarith
      · exact (lt_of_not_ge (fun hh=>h ⟨lt_of_not_ge h',hh⟩)).le.trans (le_abs_self _)
    have hZ:χ (ξ/M)=0:=hSupp _ (by rw [abs_div,abs_of_pos hM];exact (le_div_iff₀ hM).mpr (by linarith))
    exact hx (by simp [V,hZ])
  rw [←intervalIntegral.integral_eq_integral_of_support_subset hSupp']
  apply intervalIntegral.integral_congr
  intro ξ _
  unfold V B
  ring

end
end R532
