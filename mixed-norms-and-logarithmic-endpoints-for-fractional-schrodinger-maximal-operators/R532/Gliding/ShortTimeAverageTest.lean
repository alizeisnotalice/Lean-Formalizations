module
public import R532.Gliding.ShortTimeAverageConvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortAvgDiffKernel_measurable {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A):
    Measurable (shortAvgDiffKernel α s γ A):=by
  let T:=A^(-α)
  let F:ℝ×ℝ→ℂ:=fun p=>(shortTimeBump p.1:ℂ)*(shortUnitKernel α s γ (T*p.1,p.2)-shortUnitKernel α s γ (0,p.2))
  have hU:=shortUnitKernel_measurable hα hα1 hs γ
  have hF:Measurable F:=
    ((Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable).comp measurable_fst).mul
      ((hU.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).sub (hU.comp (measurable_const.prodMk measurable_snd)))
  have H:Measurable (fun x:ℝ=>∫u,F (u,x)):=hF.stronglyMeasurable.integral_prod_left'.measurable
  have hEq:shortAvgDiffKernel α s γ A=fun x=>if x=0 then shortAvgDiffKernel α s γ A 0 else ∫u,F (u,x):=by
    funext x
    by_cases hx:x=0
    · simp [hx]
    · rw [if_neg hx]
      exact shortAvgDiffKernel_time_average hα hα1 hs hs1 hb hγ hκ hA hx
  rw [hEq]
  exact measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const) H

theorem shortAvgObserve_measurable {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)(f:GlideSchwartz):
    Measurable (shortAvgObserve α A f):=by
  let F:=fun p:ℝ×ℝ=>shortAvgDiffKernel α s γ A (p.1-p.2)*shortWeightedInput s γ f p.2
  have hF:Measurable F:=((shortAvgDiffKernel_measurable hα hα1 hs hs1 hb hγ hκ hA).comp (measurable_fst.sub measurable_snd)).mul
    ((shortWeightedInput s γ f).continuous.measurable.comp measurable_snd)
  have H:shortAvgObserve α A f=fun x=>∫y,F (x,y):=funext (shortAvgObserve_convolution hα hα1 hs hs1 hb hγ hκ hA f)
  rw [H]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem shortAvgCutoffTest_observe {α:ℝ}(hα:0<α)(s γ A M x:ℝ)(hM:0<M):
    shortAvgObserve α A (shortFiniteCutoffTest s γ M hM) x=
      shortAvgCutoffKernel glideCutoff 2 M α s γ A x-actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 0 x:=by
  let f:=shortFiniteCutoffTest s γ M hM
  let Z:=actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 0 x
  let w:=fun u:ℝ=>(shortTimeBump u:ℂ)
  let F:=fun u:ℝ=>actualSmoothTruncatedKernel glideCutoff 2 M α s γ 0 0 (A^(-α)*u) x
  have hZ:f x=Z:=by rw [←shortObserve_zero α f x];exact shortFiniteCutoffTest_observe α s γ M 0 x hM
  have hF:Measurable F:=(shortTruncated_joint_measurable hα glideCutoff glideCutoff_smooth.continuous (S:=2) (M:=M) (by norm_num) hM s γ).comp
    (measurable_const.mul measurable_id |>.prodMk measurable_const)
  have hw:Integrable w:=Complex.ofRealCLM.integrable_comp shortTimeBump_integrable
  have hI:Integrable (fun u=>w u*F u):=by
    let P:=Icc (-(M*2)) (M*2)
    let a:=fun ξ:ℝ=>(glideCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 0 x ξ
    have ha:Continuous a:=(Complex.continuous_ofReal.comp (glideCutoff_smooth.continuous.comp (continuous_id.div_const _))).mul (actualFractionalPhysicalRay_continuous hα 1 s γ 0 0 0 x)
    have hIa:IntegrableOn a P:=ha.continuousOn.integrableOn_compact isCompact_Icc
    let C:=(∫ξ in P,‖a ξ‖)/(2*Real.pi)
    have H:∀u:ℝ,‖F u‖≤C:=by
      intro u
      unfold F actualSmoothTruncatedKernel
      rw [norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,intervalIntegral.integral_of_le (by linarith)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (norm_integral_le_integral_norm _).trans ?_
      simp_rw [shortPhysicalRay_time_factor α s γ (A^(-α)*u),←mul_assoc,norm_mul,actualPhaseExp_norm,mul_one]
      have H:=setIntegral_mono_set hIa.norm (ae_of_all _ (fun _=>norm_nonneg _)) (ae_of_all (volume:Measure ℝ) (fun z (hz:z∈Ioc (-(M*2)) (M*2))=>show z∈P from Ioc_subset_Icc_self hz))
      simpa only [a,norm_mul] using H
    exact hw.mul_bdd hF.aestronglyMeasurable (ae_of_all _ H)
  unfold shortAvgObserve shortDifferenceObserve
  change (∫u,w u*(glideObserve α (A^(-α)*u) f x-f x))=_
  have HF(u:ℝ):glideObserve α (A^(-α)*u) f x=F u:=shortFiniteCutoffTest_observe α s γ M (A^(-α)*u) x hM
  simp_rw [HF,hZ,mul_sub]
  change (∫u,w u*F u-w u*Z)=_
  rw [integral_sub hI (hw.mul_const Z),integral_mul_const]
  have hw1:(∫u,w u)=1:=by unfold w;rw [integral_complex_ofReal,shortTimeBump_mass,Complex.ofReal_one]
  rw [hw1,one_mul]
  rw [←shortAvgCutoff_swap hα glideCutoff glideCutoff_smooth.continuous (S:=2) (M:=M) (by norm_num) hM s γ A x]

theorem shortAvgCutoffTest_limit {α s γ A x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(hA:1≤A)(hx:x≠0):
    Tendsto (fun n:ℕ=>shortAvgObserve α A (shortFiniteCutoffTest s γ ((n:ℝ)+1) (by positivity)) x) atTop
      (𝓝 (shortAvgDiffKernel α s γ A x)):=by
  have H:=shortAvgCutoff_limit hα hs hs1 γ A x hA glideCutoff glideCutoff_smooth.continuous glideCutoff_bounds (S:=2) (by norm_num)
    (glideCutoff_one (by norm_num)) (fun u hu=>glideCutoff_zero hu)
  have H0:=actual_kernel_smooth_limit hα hα1 hs (t:=0) (by norm_num) hx γ 0 0 glideCutoff
    (glideCutoff_smooth.of_le (by simp)) glideCutoff_even (a:=1) (S:=2) (by norm_num) (by norm_num)
    (fun z hz=>glideCutoff_one (by rw [abs_of_nonneg hz.1];exact hz.2))
  have hN:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop.mpr (fun b=>by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;linarith)
  refine ((H.sub H0).comp hN).congr' ?_
  exact Eventually.of_forall (fun n=>(shortAvgCutoffTest_observe hα s γ A ((n:ℝ)+1) x (by positivity)).symm)

end
end R532
