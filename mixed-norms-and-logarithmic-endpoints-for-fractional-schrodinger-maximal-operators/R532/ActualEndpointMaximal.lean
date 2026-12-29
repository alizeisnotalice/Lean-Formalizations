module
public import R532.ActualEndpointConvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEndpoint_multiplier_continuous {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ):
    Continuous (fun p:ℝ×ℝ=>actualEndpointMultiplier α s γ κ τ p.1 p.2 f):=by
  obtain ⟨C,hC,hB⟩:=actualEndpointAmplitude_bound hs γ κ τ
  let F:ℝ×ℝ→ℝ→ℂ:=fun p ξ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ p.1 p.2 ξ*actualEndpointFourier f ξ
  have H:Continuous (fun p=>∫ξ,F p ξ):=by
    apply continuous_of_dominated (bound:=fun ξ=>C*‖actualEndpointFourier f ξ‖)
    · intro p
      exact ((actualFractionalPhysicalRay_continuous hα 1 s γ κ τ p.1 p.2).mul
        (actualEndpointFourier_continuous f)).aestronglyMeasurable
    · intro p
      exact ae_of_all _ (fun ξ=>by
        unfold F
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold actualFractionalPhysicalRayIntegrand
        rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
          (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one ξ)) _) (actualLogWeight_pos γ κ τ _))]
        exact hB ξ)
    · exact (actualEndpointFourier_integrable f).norm.const_mul C
    · apply ae_of_all
      intro ξ
      have h:Continuous (fun p:ℝ×ℝ=>1*p.2*ξ+p.1*|ξ|^α):=
        ((continuous_const.mul continuous_snd).mul continuous_const).add (continuous_fst.mul continuous_const)
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h).mul continuous_const))).mul continuous_const
  exact H.div_const _

/-- Clipping rational times to the physical observation interval keeps the
supremum countable without discarding either endpoint. -/
def actualEndpointTime (t:ℝ):ℝ:=max (-1) (min 1 t)

theorem actualEndpointTime_abs (t:ℝ):|actualEndpointTime t|≤1:=by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem actualEndpointTime_eq {t:ℝ}(ht:|t|≤1):actualEndpointTime t=t:=by
  obtain ⟨h₁,h₂⟩:=abs_le.mp ht
  unfold actualEndpointTime
  rw [min_eq_right h₂,max_eq_right h₁]

def actualEndpointMaximal (α s γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ)(x:ℝ):ℝ≥0∞:=
  ⨆ t:ℚ, ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (t:ℝ)) x f‖

theorem actualEndpointMaximal_measurable {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ:ℝ)(f:SchwartzMap ℝ ℂ):
    Measurable (actualEndpointMaximal α s γ κ τ f):=by
  unfold actualEndpointMaximal
  apply Measurable.iSup
  intro t
  exact (((actualEndpoint_multiplier_continuous hα hs γ κ τ f).comp
    (continuous_const.prodMk continuous_id)).norm.measurable).ennreal_ofReal

theorem actualEndpoint_maximal_norm_le {α s t:ℝ}(hα:0<α)(hs:0<s)(ht:|t|≤1)
    (γ κ τ x:ℝ)(f:SchwartzMap ℝ ℂ):
    ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t x f‖≤actualEndpointMaximal α s γ κ τ f x:=by
  let L:=actualEndpointMaximal α s γ κ τ f x
  let g:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime t) x f‖
  have hTime:Continuous actualEndpointTime:=continuous_const.max (continuous_const.min continuous_id)
  have hg:Continuous g:=ENNReal.continuous_ofReal.comp
    (((actualEndpoint_multiplier_continuous hα hs γ κ τ f).comp (hTime.prodMk continuous_const)).norm)
  have H:∀t:ℝ,g t≤L:=by
    intro t
    refine Rat.denseRange_cast.induction_on t (isClosed_le hg continuous_const) ?_
    intro q
    exact le_iSup (fun q:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (q:ℝ)) x f‖) q
  have h:=H t
  unfold g L at h
  rwa [actualEndpointTime_eq ht] at h

theorem actualEndpoint_kernel_ae_measurable {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t|≤1)(γ κ τ x:ℝ):
    AEStronglyMeasurable (fun y=>actualFractionalKernel α s γ κ τ t (x-y)) (volume:Measure ℝ):=by
  let K:=fun N:ℕ=>actualSmoothTruncatedKernel actualEndpointCutoff 4 (N+1:ℝ) α s γ κ τ t
  apply aestronglyMeasurable_of_tendsto_ae (atTop:Filter ℕ)
    (f:=fun N:ℕ=>fun y:ℝ=>K N (x-y))
  · intro N
    exact ((actualEndpoint_truncated_measurable hα (show 0<(N+1:ℝ) by positivity) s γ κ τ t).comp_measurable
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  · filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
    exact (actual_kernel_smooth_limit hα hα1 hs ht (sub_ne_zero.mpr hy.symm) γ κ τ
      actualEndpointCutoff (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even
      (a:=1) (S:=4) (by norm_num) (by norm_num)
      (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem actualEndpoint_kernel_bound_integral {α s t:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (ht:|t|≤1)(γ κ τ x:ℝ)(f:SchwartzMap ℝ ℂ)
    {E:ℝ→ℝ}(hE:Integrable E)(hPos:∀x,0≤E x)
    (hB:∀r:ℝ,r≠0→‖actualFractionalKernel α s γ κ τ t r‖≤E r):
    Integrable (fun y=>actualFractionalKernel α s γ κ τ t (x-y)*f y) ∧
      ‖∫y,actualFractionalKernel α s γ κ τ t (x-y)*f y‖≤∫y,E (x-y)*‖f y‖:=by
  let C:=SchwartzMap.seminorm ℝ 0 0 f
  have hC:0≤C:=apply_nonneg _ _
  have hD:Integrable (fun y=>E (x-y)*‖f y‖):=by
    apply ((actualEndpoint_reflected_integrable hE x).mul_const C).mono'
      ((actualEndpoint_reflected_integrable hE x).aestronglyMeasurable.mul f.continuous.norm.aestronglyMeasurable)
    exact ae_of_all _ (fun y=>by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hPos _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f y) (hPos _))
  have H:∀ᵐ y ∂(volume:Measure ℝ),‖actualFractionalKernel α s γ κ τ t (x-y)*f y‖≤E (x-y)*‖f y‖:=by
    filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _ (sub_ne_zero.mpr hy.symm)) (norm_nonneg _)
  have hI:Integrable (fun y=>actualFractionalKernel α s γ κ τ t (x-y)*f y):=
    hD.mono' ((actualEndpoint_kernel_ae_measurable hα hα1 hs ht γ κ τ x).mul f.continuous.aestronglyMeasurable) H
  exact ⟨hI,(norm_integral_le_integral_norm _).trans (integral_mono_ae hI.norm hD H)⟩

theorem actualEndpoint_maximal_envelope {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ x:ℝ)(f:SchwartzMap ℝ ℂ)
    {E:ℝ→ℝ}(hE:Integrable E)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ, |t|≤1→∀r:ℝ,r≠0→
      ‖actualFractionalKernel α s γ κ τ t r‖≤E r ∧
      ∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ κ τ t r‖≤E r):
    actualEndpointMaximal α s γ κ τ f x≤ENNReal.ofReal (∫y,E (x-y)*‖f y‖):=by
  unfold actualEndpointMaximal
  apply iSup_le
  intro q
  let t:=actualEndpointTime (q:ℝ)
  have ht:=actualEndpointTime_abs (q:ℝ)
  change ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ t x f‖≤_
  apply ENNReal.ofReal_le_ofReal
  rw [actualEndpoint_convolution hα hα1 hs ht γ κ τ x f hE hPos (fun r hr=>(hB t ht r hr).2)]
  exact (actualEndpoint_kernel_bound_integral hα hα1 hs ht γ κ τ x f hE hPos (fun r hr=>(hB t ht r hr).1)).2

end
end R532
