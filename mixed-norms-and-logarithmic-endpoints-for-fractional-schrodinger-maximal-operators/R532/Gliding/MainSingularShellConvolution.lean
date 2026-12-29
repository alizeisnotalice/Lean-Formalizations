module
public import R532.Gliding.MainSingularShellCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularKernel_measurable {α s γ t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(ht:|t|≤1):
    Measurable (actualFractionalKernel α s γ 0 0 t):=by
  let V:=fun n:ℕ=>fun z:ℝ=>if z=0 then actualFractionalKernel α s γ 0 0 t 0 else
    actualEndpointMultiplier α s γ 0 0 t z (mainSingularTest ((n:ℝ)+1) (by positivity))
  have hV:∀n,Measurable (V n):=fun n=>measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    (((actualEndpoint_multiplier_continuous hα hs γ 0 0 _).comp (continuous_const.prodMk continuous_id)).measurable)
  apply measurable_of_tendsto_metrizable hV
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases hz:z=0
  · subst z;simpa [V] using (tendsto_const_nhds (x:=actualFractionalKernel α s γ 0 0 t 0) (f:=atTop))
  · simpa only [V,if_neg hz] using mainSingularTest_limit (γ:=γ) hα hα1 hs ht hz

theorem mainSingular_shell_convolution {α s γ t ε R:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(ht:|t|≤1)
    (hε:0<ε)(hR:0<R)(g:GlideSchwartz):
    actualEndpointMultiplier α s γ 0 0 t 0 (mainSingularShellProduct ε R hR g)=
      ∫y,((mainSingularShellCutoff ε R y:ℂ)*actualFractionalKernel α s γ 0 0 t (-y))*g y:=by
  let f:=mainSingularShellProduct ε R hR g
  let u:=fun n:ℕ=>(n:ℝ)+1
  let K:=actualFractionalKernel α s γ 0 0 t
  let Kt:=fun n:ℕ=>actualSmoothTruncatedKernel actualEndpointCutoff 4 (u n) α s γ 0 0 t
  let V:=fun n:ℕ=>fun y:ℝ=>Kt n (-y)*f y
  obtain ⟨E,hE,⟨C,hC,hBound⟩,hAll⟩:=actual_kernel_smooth_away_envelope hα hα1 hs hs1 γ 0 0 actualEndpointCutoff
    actualEndpointCutoff_smooth actualEndpointCutoff_even (S:=3) (by norm_num) actualEndpointCutoff_zero hε
  have hu:Tendsto u atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;unfold u;linarith)
  have H1:Tendsto (fun n=>∫y,V n y) atTop (𝓝 (actualEndpointMultiplier α s γ 0 0 t 0 f)):=by
    refine ((actualEndpointTruncatedMultiplier_limit hα hs γ 0 0 t 0 f).comp hu).congr' ?_
    apply Eventually.of_forall
    intro n
    rw [Function.comp_apply,actualEndpoint_truncated_convolution hα (by unfold u;positivity)]
    simp only [V,Kt,zero_sub]
  have H2:Tendsto (fun n=>∫y,V n y) atTop (𝓝 (∫y,K (-y)*f y)):=by
    apply tendsto_integral_of_dominated_convergence (fun y=>C*‖f y‖)
    · intro n
      exact ((actualEndpoint_truncated_measurable hα (M:=u n) (by unfold u;positivity) s γ 0 0 t).comp_measurable continuous_neg.measurable).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable
    · exact f.integrable.norm.const_mul C
    · intro n
      apply ae_of_all
      intro y
      by_cases hy:|y|≤ε
      · have hf:f y=0:=by unfold f;rw [mainSingularShellProduct_apply,mainSingularShellCutoff_inner_zero hε hy];simp
        simp [V,hf]
      · have hn:1≤u n:=by unfold u;linarith [Nat.cast_nonneg (α:=ℝ) n]
        have HH:‖Kt n (-y)‖≤C:=by
          simpa only [Kt,show (3:ℝ)+1=4 by norm_num] using (hAll (u n) hn t ht (-y) (by rw [abs_neg];exact le_of_not_ge hy)).trans (hBound _).2
        unfold V;rw [norm_mul]
        exact mul_le_mul_of_nonneg_right HH (norm_nonneg _)
    · apply ae_of_all
      intro y
      by_cases hy:|y|≤ε
      · have hf:f y=0:=by unfold f;rw [mainSingularShellProduct_apply,mainSingularShellCutoff_inner_zero hε hy];simp
        simp [V,hf]
      · have hy0:y≠0:=fun h=>hy (by simp [h,hε.le])
        have HH:=actual_kernel_smooth_limit hα hα1 hs ht (neg_ne_zero.mpr hy0) γ 0 0 actualEndpointCutoff
          (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even (a:=1) (S:=4) (by norm_num) (by norm_num)
          (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))
        exact (HH.comp hu).mul_const (f y)
  rw [tendsto_nhds_unique H1 H2]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by unfold f K;dsimp only;rw [mainSingularShellProduct_apply];ring)

end
end R532
