module
public import R532.ActualBlowupMainBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_ratio_modulus {K M:ℂ}{η:ℝ}(hM:M≠0)
    (h:‖K/M-1‖<η):(1-η)*‖M‖≤‖K‖∧‖K‖≤(1+η)*‖M‖:=by
  have h0:0<‖M‖:=norm_pos_iff.mpr hM
  have H:‖K-M‖≤η*‖M‖:=by
    have he:(K/M-1)*M=K-M:=by field_simp
    have i:=mul_le_mul_of_nonneg_right h.le (norm_nonneg M)
    rw [←norm_mul,he] at i
    exact i
  have H1:=norm_add_le (K-M) M
  have H2:=norm_add_le (M-K) K
  rw [sub_add_cancel] at H1 H2
  rw [norm_sub_rev] at H2
  constructor <;> nlinarith only [H,H1,H2]

theorem actualBlowup_main_ne {α s γ κ τ t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    actualFractionalStationaryMain α s γ κ τ t r≠0:=by
  apply norm_pos_iff.mp
  rw [actualBlowup_main_modulus hα hα1 ht hr]
  exact mul_pos (div_pos (mul_pos (actualBlowupCoefficient_pos hα hα1) (Real.sqrt_pos.mpr ht)) hr)
    (div_pos (Real.rpow_pos_of_pos (actualStarFrequency_pos hα ht hr) _) (actualLogWeight_pos _ _ _ _))

/-- True two-sided uniform near-origin sharp power estimates, with an
integrable low-oscillation remainder and exact one-sided radial main
coefficient. -/
theorem actualBlowup_near_power {α η:ℝ}(hα:0<α)(hα1:α<1)(hη:0<η)(hη1:η<1):
    ∃r₀ B:ℝ,0<r₀∧r₀<1∧0<B∧∀ε∈Ioo 0 ((1-α)/4),
      ∀r∈Ioo 0 r₀,
      (∀t∈Icc (0:ℝ) 1,‖actualFractionalKernel α (α/2+ε) 0 0 0 t r‖≤
        B*r^(α/2-1)+(1+η)*actualBlowupPowerProfile α ε r)∧
      (1-η)*actualBlowupPowerProfile α ε r≤‖actualFractionalKernel α (α/2+ε) 0 0 0 1 r‖:=by
  obtain ⟨A,hA,hUni⟩:=actual_fractional_stationary_uniform_scale (a:=α) (b:=α) (slo:=α/2) (D:=2)
    hα hα1 (by positivity) η hη
  obtain ⟨B,hB,hLow⟩:=actualBlowup_bounded_scale_kernel hα hα1 (slo:=α/2) (D:=2)
    (by positivity) (by linarith) (by norm_num) hA
  have HT:∀ᶠ r in 𝓝[>] (0:ℝ),A≤actualStarScale α 1 r:=
    (actualStarScale_atTop hα hα1 zero_lt_one).eventually (eventually_ge_atTop A)
  obtain ⟨R,hR,hR'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp HT
  let r₀:=min R (1/2)
  have hr₀:0<r₀:=lt_min hR (by norm_num)
  have hr₁:r₀<1:=(min_le_right _ _).trans_lt (by norm_num)
  refine ⟨r₀,B,hr₀,hr₁,hB,fun ε hε r hr=>?_⟩
  have hs:α/2+ε∈Icc (α/2) (1/2):=⟨by linarith [hε.1],by linarith [hε.2]⟩
  have hZ:(0:ℝ)∈Icc (-2) 2:=by norm_num
  have hP0:0≤actualBlowupPowerProfile α ε r:=by
    unfold actualBlowupPowerProfile
    exact mul_nonneg (mul_nonneg (actualBlowupCoefficient_pos hα hα1).le (Real.rpow_nonneg hα.le _)) (Real.rpow_nonneg hr.1.le _)
  have hR0:0≤B*r^(α/2-1):=mul_nonneg hB.le (Real.rpow_nonneg hr.1.le _)
  have h1:A≤actualStarScale α 1 r:=hR' ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have H1:=hUni α ⟨le_rfl,le_rfl⟩ _ hs 0 hZ 0 hZ 0 hZ 1 (by norm_num) r hr.1 h1
  have hMain1:= actualBlowup_ratio_modulus
    (actualBlowup_main_ne (s:=α/2+ε) (γ:=0) (κ:=0) (τ:=0) hα hα1 zero_lt_one hr.1) H1
  rw [actualBlowup_main_power hα hα1 zero_lt_one hr.1,Real.one_rpow,one_mul] at hMain1
  refine ⟨?_,hMain1.1⟩
  intro t ht
  by_cases hL:actualStarScale α t r≤A
  · have H:=hLow _ hs 0 hZ 0 hZ 0 hZ t ht r ⟨hr.1,hr.2.le.trans hr₁.le⟩ hL
    rw [show actualLogWeight 0 0 0 (1/r)=1 by simp [actualLogWeight],div_one] at H
    refine H.trans ?_
    have hE:=Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.le.trans hr₁.le) (show α/2-1≤α/2+ε-1 by linarith [hε.1])
    exact (mul_le_mul_of_nonneg_left hE hB.le).trans (le_add_of_nonneg_right (mul_nonneg (by linarith) hP0))
  · have ht0:0<t:=by
      rcases eq_or_lt_of_le ht.1 with h|h
      · subst t
        simp [actualStarScale] at hL
        linarith
      · exact h
    have H:=hUni α ⟨le_rfl,le_rfl⟩ _ hs 0 hZ 0 hZ 0 hZ t ⟨ht0,ht.2⟩ r hr.1 (le_of_not_ge hL)
    have hBound:‖actualFractionalKernel α (α/2+ε) 0 0 0 t r‖≤
        (1+η)*‖actualFractionalStationaryMain α (α/2+ε) 0 0 0 t r‖:=
      (actualBlowup_ratio_modulus (actualBlowup_main_ne hα hα1 ht0 hr.1) H).2
    rw [actualBlowup_main_power hα hα1 ht0 hr.1] at hBound
    have he:0≤1/2-ε/(1-α):=by
      have hh:ε/(1-α)<1/4:=(div_lt_iff₀ (sub_pos.mpr hα1)).2 (by linarith [hε.2])
      linarith
    have Ht:t^(1/2-ε/(1-α))≤1:=Real.rpow_le_one ht0.le ht.2 he
    exact hBound.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right Ht hP0).trans_eq (one_mul _))
      (by linarith)).trans (le_add_of_nonneg_left hR0))

end
end R532
