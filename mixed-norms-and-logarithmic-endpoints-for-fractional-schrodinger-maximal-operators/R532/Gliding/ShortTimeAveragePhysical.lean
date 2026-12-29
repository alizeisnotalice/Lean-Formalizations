module
public import R532.Gliding.ShortTimeAveragedCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology ContDiff FourierTransform SchwartzMap Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem shortTruncated_joint_measurable {α:ℝ}(hα:0<α)(χ:ℝ→ℝ)(hχ:Continuous χ){S M:ℝ}(hS:0<S)(hM:0<M)
    (s γ:ℝ):Measurable (fun p:ℝ×ℝ=>actualSmoothTruncatedKernel χ S M α s γ 0 0 p.1 p.2):=by
  let ν:Measure ℝ:=volume.restrict (Ioc (-(M*S)) (M*S))
  let F:((ℝ×ℝ)×ℝ)→ℂ:=fun p=>(χ (p.2/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 p.1.1 p.1.2 p.2
  have hC:Continuous F:=by
    unfold F actualFractionalPhysicalRayIntegrand actualPhaseExp
    have hJ:Continuous (fun ξ:ℝ=>actualJapanese ξ^(-s)):=((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous)
    have hA:Continuous (fun ξ:ℝ=>((actualJapanese ξ^(-s)/actualLogWeight γ 0 0 ξ:ℝ):ℂ)):=
      Complex.continuous_ofReal.comp (hJ.div (actualLogWeight_smooth γ 0 0).continuous (fun x=>(actualLogWeight_pos γ 0 0 x).ne'))
    have hP:Continuous (fun p:((ℝ×ℝ)×ℝ)=>1*p.1.2*p.2+p.1.1*|p.2|^α):=
      ((continuous_const.mul continuous_fst.snd).mul continuous_snd).add (continuous_fst.fst.mul ((Real.continuous_rpow_const hα.le).comp (continuous_abs.comp continuous_snd)))
    exact (Complex.continuous_ofReal.comp (hχ.comp (continuous_snd.div_const _))).mul
      ((hA.comp continuous_snd).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hP).mul continuous_const)))
  have H:StronglyMeasurable (fun p=>∫ξ,F (p,ξ) ∂ν):=hC.stronglyMeasurable.integral_prod_right'
  have HE:(fun p:ℝ×ℝ=>actualSmoothTruncatedKernel χ S M α s γ 0 0 p.1 p.2)=fun p=>(∫ξ,F (p,ξ) ∂ν)/(2*(Real.pi:ℂ)):=by
    funext p
    unfold actualSmoothTruncatedKernel
    rw [intervalIntegral.integral_of_le (by linarith [mul_pos hM hS])]
  rw [HE]
  exact (H.div stronglyMeasurable_const).measurable

def shortUnitKernel (α s γ:ℝ)(p:ℝ×ℝ):ℂ:=
  if |p.1| ≤1 ∧ p.2≠0 then actualFractionalKernel α s γ 0 0 p.1 p.2 else 0

theorem shortUnitKernel_measurable {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ:ℝ):
    Measurable (shortUnitKernel α s γ):=by
  let V:=fun (n:ℕ)(p:ℝ×ℝ)=>if |p.1| ≤1 ∧ p.2≠0 then actualSmoothTruncatedKernel actualEndpointCutoff 4 ((n:ℝ)+1) α s γ 0 0 p.1 p.2 else 0
  have hM:∀n,Measurable (V n):=fun n=>
    (shortTruncated_joint_measurable hα actualEndpointCutoff actualEndpointCutoff_smooth.continuous (S:=4) (M:=(n:ℝ)+1) (by norm_num) (by positivity) s γ).ite
      ((measurableSet_le continuous_fst.abs.measurable measurable_const).inter ((measurableSet_eq_fun measurable_snd measurable_const).compl)) measurable_const
  apply measurable_of_tendsto_metrizable hM
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases h:|p.1| ≤1 ∧ p.2≠0
  · have H:=actual_kernel_smooth_limit hα hα1 hs h.1 h.2 γ 0 0 actualEndpointCutoff (actualEndpointCutoff_smooth.of_le (by simp))
      actualEndpointCutoff_even (a:=1) (S:=4) (by norm_num) (by norm_num) (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))
    have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
    simpa only [V,shortUnitKernel,if_pos h,Function.comp_def] using H.comp hN
  · simp [V,shortUnitKernel,h]

theorem shortAvgKernel_time_average {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A){x:ℝ}(hx:x≠0):
    shortAvgKernel α s γ A x=∫u,(shortTimeBump u:ℂ)*shortUnitKernel α s γ (A^(-α)*u,x):=by
  obtain ⟨E,hE,hPos,hB⟩:=shortTime_finite_common hα hα1 hs hs1 hb hγ hκ
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _
  have hT1:T≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  let F:=fun M u:ℝ=>(shortTimeBump u:ℂ)*actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 (T*u) x
  let V:=fun u:ℝ=>(shortTimeBump u:ℂ)*shortUnitKernel α s γ (T*u,x)
  have hLim:Tendsto (fun M:ℝ=>∫u,F M u) atTop (𝓝 (∫u,V u)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun u=>E x*shortTimeBump u)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
      exact ((Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable).mul
        ((shortTruncated_joint_measurable hα actualEndpointCutoff actualEndpointCutoff_smooth.continuous (S:=4) (M:=M) (by norm_num) hM s γ).comp
          (continuous_const.mul continuous_id |>.prodMk continuous_const).measurable)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
      apply ae_of_all
      intro u
      by_cases h:u∈Icc (1/2:ℝ) 1
      · have ht:|T*u| ≤1:=by rw [abs_mul,abs_of_pos hT,abs_of_nonneg (by linarith [h.1])];exact (mul_le_of_le_one_right hT.le h.2).trans hT1
        unfold F
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg u),mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB _ ht _ hx).2 M hM) (shortTimeBump_nonneg u)
      · rw [show F M u=0 by unfold F;rw [shortTimeBump_zero h,Complex.ofReal_zero,zero_mul],norm_zero,shortTimeBump_zero h,mul_zero]
    · exact shortTimeBump_integrable.const_mul (E x)
    · apply ae_of_all
      intro u
      by_cases h:u∈Icc (1/2:ℝ) 1
      · have ht:|T*u| ≤1:=by rw [abs_mul,abs_of_pos hT,abs_of_nonneg (by linarith [h.1])];exact (mul_le_of_le_one_right hT.le h.2).trans hT1
        have H:=actual_kernel_smooth_limit hα hα1 hs ht hx γ 0 0 actualEndpointCutoff (actualEndpointCutoff_smooth.of_le (by simp))
          actualEndpointCutoff_even (a:=1) (S:=4) (by norm_num) (by norm_num) (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))
        unfold V shortUnitKernel
        simpa only [F,if_pos (show |(T*u,x).1|≤1 ∧ (T*u,x).2≠0 from ⟨ht,hx⟩)] using H.const_mul (shortTimeBump u:ℂ)
      · simp only [F,V,shortTimeBump_zero h,Complex.ofReal_zero,zero_mul]
        exact tendsto_const_nhds
  have H:=shortAvgCutoff_limit hα hs hs1 γ A x hA actualEndpointCutoff actualEndpointCutoff_smooth.continuous
    (fun y=>⟨actualEndpointCutoff_nonneg y,actualEndpointCutoff_le_one y⟩) (S:=4) (by norm_num) (actualEndpointCutoff_one 0 (by norm_num))
    (fun y hy=>actualEndpointCutoff_zero y ((by norm_num:(3:ℝ)<4).trans_le hy))
  have H':Tendsto (fun M:ℝ=>∫u,F M u) atTop (𝓝 (shortAvgKernel α s γ A x)):=by
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
    exact (shortAvgCutoff_swap hα actualEndpointCutoff actualEndpointCutoff_smooth.continuous (S:=4) (by norm_num) hM s γ A x).symm
  exact tendsto_nhds_unique H' hLim

end
end R532
