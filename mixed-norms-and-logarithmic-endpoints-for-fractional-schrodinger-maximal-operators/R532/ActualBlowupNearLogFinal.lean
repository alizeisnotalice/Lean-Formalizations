module
public import R532.ActualBlowupNearLog

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- True two-sided near-origin uniform logarithmic main estimate. The
smaller-time part is an integrable power remainder, and the primary
large-time part has the sharp radial coefficient. -/
theorem actualBlowup_near_log {α η:ℝ}(hα:0<α)(hα1:α<1)(hη:0<η)(hη1:η<1):
    ∃r₀ B:ℝ,0<r₀∧r₀<1∧0<B∧∀ε∈Ioo 0 (1:ℝ),
      ∀r∈Ioo 0 r₀,
      (∀t∈Icc (0:ℝ) 1,‖actualFractionalKernel α (α/2) (1+ε) 0 0 t r‖≤
        B*r^(α/2-1)+(1+η)*actualBlowupCoefficient α*r^(η/4-1)+
         ((1+η)*(1-η)^(-2:ℝ))*actualBlowupLogProfile α ε r)∧
      ((1-η)*(1+η)^(-2:ℝ))*actualBlowupLogProfile α ε r≤‖actualFractionalKernel α (α/2) (1+ε) 0 0 1 r‖:=by
  obtain ⟨A,hA,hUni⟩:=actual_fractional_stationary_uniform_scale (a:=α) (b:=α) (slo:=α/2) (D:=2)
    hα hα1 (by positivity) η hη
  obtain ⟨B,hB,hLow⟩:=actualBlowup_bounded_scale_kernel hα hα1 (slo:=α/2) (D:=2)
    (by positivity) (by linarith) (by norm_num) hA
  obtain ⟨S,hS,hS1,hLog⟩:=actualBlowup_log_near_bound hα hα1 hη hη1
  have HT:∀ᶠ r in 𝓝[>] (0:ℝ),A≤actualStarScale α 1 r:=
    (actualStarScale_atTop hα hα1 zero_lt_one).eventually (eventually_ge_atTop A)
  obtain ⟨R,hR,hR'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp HT
  let r₀:=min S R
  have hr₀:0<r₀:=lt_min hS hR
  have hr₁:r₀<1:=(min_le_left _ _).trans_lt hS1
  refine ⟨r₀,B,hr₀,hr₁,hB,fun ε hε r hr=>?_⟩
  have hs:α/2∈Icc (α/2) (1/2):=⟨le_rfl,by linarith⟩
  have hZ:(0:ℝ)∈Icc (-2) 2:=by norm_num
  have hG:1+ε∈Icc (-2) (2:ℝ):=⟨by linarith [hε.1],by linarith [hε.2]⟩
  have hP0:0≤actualBlowupLogProfile α ε r:=(actualBlowup_logProfile_pos hα hα1 hr.1 (hr.2.trans hr₁)).le
  have hR0:0≤B*r^(α/2-1):=mul_nonneg hB.le (Real.rpow_nonneg hr.1.le _)
  have hQ:0≤(1+η)*actualBlowupCoefficient α*r^(η/4-1):=mul_nonneg (mul_nonneg (by linarith)
     (actualBlowupCoefficient_pos hα hα1).le) (Real.rpow_nonneg hr.1.le _)
  have hT:0≤((1+η)*(1-η)^(-2:ℝ))*actualBlowupLogProfile α ε r:=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr hη1.le) _)) hP0
  have hLogs:=hLog r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have h1:A≤actualStarScale α 1 r:=hR' ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
  have H1:=hUni α ⟨le_rfl,le_rfl⟩ _ hs _ hG 0 hZ 0 hZ 1 (by norm_num) r hr.1 h1
  have hMain1:=actualBlowup_ratio_modulus (actualBlowup_main_ne (s:=α/2) (γ:=1+ε) (κ:=0) (τ:=0) hα hα1 zero_lt_one hr.1) H1
  have hLower:=actualBlowup_log_time_one_lower hα hα1 hε.1.le hε.2.le hη hr.1 (hr.2.trans hr₁) hLogs.2
  refine ⟨?_,?_⟩
  · intro t ht
    by_cases hL:actualStarScale α t r≤A
    · have H:=hLow _ hs _ hG 0 hZ 0 hZ t ht r ⟨hr.1,hr.2.le.trans hr₁.le⟩ hL
      have hW:1≤actualLogWeight (1+ε) 0 0 (1/r):=actualBlowup_nonnegative_logWeight _ _ _ _ (by linarith [hε.1]) le_rfl le_rfl
      exact H.trans ((div_le_self hR0 hW).trans (by linarith only [hQ,hT]))
    · have ht0:0<t:=by
        rcases eq_or_lt_of_le ht.1 with h|h
        · subst t
          simp [actualStarScale] at hL
          linarith
        · exact h
      have H:=hUni α ⟨le_rfl,le_rfl⟩ _ hs _ hG 0 hZ 0 hZ t ⟨ht0,ht.2⟩ r hr.1 (le_of_not_ge hL)
      have hBound:‖actualFractionalKernel α (α/2) (1+ε) 0 0 t r‖≤
          (1+η)*‖actualFractionalStationaryMain α (α/2) (1+ε) 0 0 t r‖:=
        (actualBlowup_ratio_modulus (actualBlowup_main_ne hα hα1 ht0 hr.1) H).2
      rcases le_total (r^(η/2)) t with hSmall|hSmall
      · have hM:=actualBlowup_log_large_time hα hα1 hε.1.le hε.2.le hη hη1 ht0 ht.2 hr.1
          (hr.2.trans hr₁) (hLogs.1 t ⟨hSmall,ht.2⟩)
        have hM':‖actualFractionalKernel α (α/2) (1+ε) 0 0 t r‖≤((1+η)*(1-η)^(-2:ℝ))*actualBlowupLogProfile α ε r:=
          hBound.trans ((mul_le_mul_of_nonneg_left hM (by linarith)).trans_eq (by ring))
        exact hM'.trans (by linarith only [hR0,hQ])
      · have hM:=actualBlowup_log_small_time (ε:=ε) hα hα1 hε.1.le hη ht0 hr.1 hSmall
        have hM':‖actualFractionalKernel α (α/2) (1+ε) 0 0 t r‖≤(1+η)*actualBlowupCoefficient α*r^(η/4-1):=
          hBound.trans ((mul_le_mul_of_nonneg_left hM (by linarith)).trans_eq (by ring))
        exact hM'.trans (by linarith only [hR0,hT])
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hLower (sub_nonneg.mpr hη1.le)).trans hMain1.1

end
end R532
