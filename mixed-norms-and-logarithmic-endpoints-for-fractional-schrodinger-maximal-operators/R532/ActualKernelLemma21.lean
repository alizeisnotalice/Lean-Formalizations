module
public import R532.ActualFractionalUniformCompact
public import R532.ActualKernelSmoothCutoff
public import R532.ActualKernelFarCompactHigh

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_kernel_physical_ray_limit {α s t r δ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t| ≤1)(hr:0<r)(hδ:δ=1∨δ= -1)(γ κ τ:ℝ):
    Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ) atTop
      (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r))) :=by
  by_cases hr1:r≤1
  · rcases le_total 0 t with h|h
    · exact actualEnvelopePhysicalRay_actual_limit hα hα1 hs h hr hr1 hδ γ κ τ
    · have hδ':(-δ)=1∨(-δ)= -1:=by rcases hδ with rfl|rfl <;> norm_num
      have H:=actualEnvelopePhysicalRay_actual_limit hα hα1 hs (neg_nonneg.mpr h) hr hr1 hδ' γ κ τ
      have H':Tendsto (fun R:ℝ=>(starRingEnd ℂ) (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ (-t) r ξ)) atTop
          (𝓝 ((starRingEnd ℂ) (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ (-t) r)))):=
        Complex.continuous_conj.continuousAt.tendsto.comp H
      have HT:Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ) atTop
          (𝓝 ((starRingEnd ℂ) (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ (-t) r)))):=by
        apply H'.congr'
        filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
        change (starRingEnd ℂ) (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ (-t) r ξ)=_
        simp_rw [intervalIntegral.integral_of_le hR]
        rw [←integral_conj]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro ξ hξ
        have H:=actualFractionalPhysicalRay_time_conj α s γ κ τ (-t) r δ ξ
        rw [neg_neg] at H
        exact H.symm
      have hE:actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r)=_:=HT.limUnder_eq
      rw [hE]
      exact HT
  · exact actualFarRay_actual_limit hα hα1 hs γ κ τ hδ ht (le_of_not_ge hr1)

theorem actual_kernel_physical_symmetric_limit {α s t x:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t| ≤1)(hx:x≠0)(γ κ τ:ℝ):
    Tendsto (fun R:ℝ=>(∫ξ in -R..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ)/(2*(Real.pi:ℂ)))
      atTop (𝓝 (actualFractionalKernel α s γ κ τ t x)):=by
  have hR(δ:ℝ)(hδ:δ=1∨δ= -1):
      Tendsto (fun R:ℝ=>∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x ξ) atTop
        (𝓝 (actualImproperPositiveRay (actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x))) :=by
    rcases lt_or_gt_of_ne hx with h|h
    · have hδ':(-δ)=1∨(-δ)= -1:=by rcases hδ with rfl|rfl <;> norm_num
      have HE:actualFractionalPhysicalRayIntegrand α δ s γ κ τ t x=
        actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ t (-x):=by
        funext ξ
        have H:=actualFractionalPhysicalRay_xneg α s γ κ τ t (-x) ξ δ
        rwa [neg_neg] at H
      rw [HE]
      exact actual_kernel_physical_ray_limit hα hα1 hs ht (neg_pos.mpr h) hδ' γ κ τ
    · exact actual_kernel_physical_ray_limit hα hα1 hs ht h hδ γ κ τ
  have H₁:=hR 1 (Or.inl rfl)
  have H₂:=hR (-1) (Or.inr rfl)
  have HH:=(H₁.add H₂).div_const (2*(Real.pi:ℂ))
  unfold actualFractionalKernel
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR'
  change ((∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ)+
    (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-1) s γ κ τ t x ξ))/(2*(Real.pi:ℂ))=_
  rw [actualFractionalPhysical_symm_split hα s γ κ τ t x hR']

/-- The original zero-time limit of the SAME actual physical kernel,
in the precise Gamma × sine normalization. -/
theorem actual_kernel_zero_literal {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    Tendsto (fun r:ℝ=>((r^(1-s)*actualLogWeight γ κ τ (1/r):ℝ):ℂ)*actualFractionalKernel α s γ κ τ 0 r)
      (𝓝[>] 0) (𝓝 ((Real.Gamma (1-s)*Real.sin (Real.pi*s/2)/Real.pi:ℝ):ℂ)):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_bessel_kernel_asymptotic hs hs1 γ κ τ)
  apply H.congr'
  have h1:∀ᶠ r in 𝓝[>] (0:ℝ),r≤1:=(nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (Iic_mem_nhds zero_lt_one)
  filter_upwards [h1,self_mem_nhdsWithin] with r hr1 hr
  change (((r^(1-s)*actualLogWeight γ κ τ (1/r)*actualBesselKernel0 s γ κ τ r:ℝ):ℂ))=_
  rw [actual_kernel_zero_crosswalk hα hα1 hs hs1 hr hr1 γ κ τ,Complex.ofReal_mul]

end
end R532
