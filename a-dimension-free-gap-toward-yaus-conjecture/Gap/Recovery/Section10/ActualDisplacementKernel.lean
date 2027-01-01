module

public import Gap.Recovery.ActualRecoveryRetainedSelection
public import Gap.Endpoint.ActualFrequencyAverage
public import Gap.Endpoint.CommonRetainedPhaseVolume

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving
open scoped ENNReal ContDiff NNReal Topology

/-- The real original heat observation and its nonnegative kernel
integral are exactly the same on the actual supported patch law. -/
theorem actual_observedPairProfile_ofReal {n : ℕ} (hn : 0<n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {F : Amb n→Amb n→ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hF0 : ∀ y x, 0≤F y x) (hFB : ∀ y x, F y x≤B)
    {t r : ℝ}(htr : 0<r*t):
    ENNReal.ofReal (observedPairProfile μ t F r)=
      ∫⁻y,∫⁻x,ENNReal.ofReal (kernel n (r*t) x y) *
        ENNReal.ofReal (F y x) ∂round n∂μ:=by
  have hPair : ∀ᵐ y ∂μ, 0≤pairHeat n t F r y ∧ pairHeat n t F r y≤B := by
    filter_upwards [hμ] with y hy
    refine ⟨integral_nonneg_of_ae ((round_support n).mono fun x hx=>?_),?_⟩
    · exact mul_nonneg (kernel_positive hn htr hy hx).le (hF0 y x)
    · exact (le_abs_self _).trans (pairHeat_abs_le hn htr hy hF (fun x _=>by
        rw [abs_of_nonneg (hF0 y x)];exact hFB y x))
  have hI : Integrable (pairHeat n t F r) μ := Integrable.of_bound
    ((pairHeat_measurable n t hF).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (hPair.mono fun _ hy=>by rw [Real.norm_of_nonneg hy.1];exact hy.2)
  unfold observedPairProfile
  rw [ofReal_integral_eq_lintegral_ofReal hI (hPair.mono fun _ hy=>hy.1)]
  apply lintegral_congr_ae
  filter_upwards [hμ] with y hy
  have hf:Measurable (F y):=hF.comp (measurable_const.prodMk measurable_id)
  have hfi : Integrable (F y) (round n):=
    (bounded_round_measurable_toLp hf (fun x _=>by rw [abs_of_nonneg (hF0 y x)];exact hFB y x)).integrable (by norm_num)
  have hKi:=integrable_heatKernel_times hfi hn htr y
  unfold pairHeat
  rw [ofReal_integral_eq_lintegral_ofReal hKi ((round_support n).mono (fun x hx=>
    mul_nonneg (kernel_positive hn htr hy hx).le (hF0 y x)))]
  apply lintegral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [ENNReal.ofReal_mul (kernel_positive hn htr hy hx).le,kernel_symm]

namespace RecoveryGradientList

theorem displacementRow_kernel {n : ℕ}{ι : Type*}(L : RecoveryGradientList n ι)
    (hn : 0<n)(i : ι){t r : ℝ}(ht : 0<t)(hr : 0<r)(d : ℝ):
    L.displacementRow d i t r =
      ∫⁻y,∫⁻x,ENNReal.ofReal (Heat.kernel n (r*t) x y)*
        (if d < |L.f i x - L.f i y| then 1 else 0) ∂round n∂L.patch i t:=by
  let _ : IsFiniteMeasure (L.patch i t):=L.patch_finite i t
  have H:=actual_observedPairProfile_ofReal hn (L.patch i t) (L.patch_support i t)
    (largeDisplacementIndicator_uncurry_measurable (L.f_smooth i).continuous d)
    (B:=1) (by intro y x;unfold largeDisplacementIndicator;split_ifs <;> norm_num)
    (by intro y x;unfold largeDisplacementIndicator;split_ifs <;> norm_num) (mul_pos hr ht)
  change ENNReal.ofReal (observedPairProfile (L.patch i t) t (largeDisplacementIndicator d (L.f i)) r)=_
  rw [H]
  congr with y
  congr with x
  unfold largeDisplacementIndicator
  split_ifs <;> simp

end RecoveryGradientList

end YauGap.Recovery
