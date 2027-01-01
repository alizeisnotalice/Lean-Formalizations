module
public import Gap.Core.Entropy.Orbit

/-! # Decay to probability area and the vanishing entropy limit -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Entropy
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Endpoint
variable {n : ℕ} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

theorem profile_limit (hn : 0 < n) (r : ℝ) : Tendsto (fun t => profile n t r) atTop (𝓝 1) := by
  let c (l : ℕ) : ℝ := if l = 0 then 1 else 0
  have he : (∑' l : ℕ, c l) = 1 := by simp [c]
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence (majorant_summable hn 1 |r| zero_lt_one) ?_ ?_
  · intro l
    by_cases hl : l = 0
    · subst l
      simp [term,wave,zonal,transform,dual_diag,c]
    · have hw : Tendsto (wave n l) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (rate_pos hn (Nat.pos_of_ne_zero hl))))
      simpa only [c,ite_eq_right hl,term,pow_zero,one_mul,zero_mul] using
        hw.mul_const (zonal n 0 l r)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    exact fun l => term_bound hn 0 0 l ht le_rfl

theorem U_limit (hn : 0 < n) (hf : Continuous f) (hx : x ∈ shell n) :
    Tendsto (fun t => U f t x) atTop (𝓝 (∫ z, f z ∂round n)) := by
  let C := ∑' l, majorant n 1 1 1 l
  have he : (fun t => U f t x) =ᶠ[atTop]
      fun t => ∫ y, kernel n t x y * f y ∂round n := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [U,heatApply,ite_eq_right ht.ne']
  apply Tendsto.congr' he.symm
  refine tendsto_integral_filter_of_dominated_convergence (fun z => C*‖f z‖) ?_ ?_
    ((round_int hn hf).norm.const_mul C) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ((kernel_slice hn ht x).continuous.mul hf).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    filter_upwards [round_support n] with y hy
    have hr := coord_range hn hx hy
    have hs := (summable_term hn 0 0 (zero_lt_one.trans_le ht) (coord x y)).norm
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm hs).trans
    exact hs.tsum_le_tsum (fun l => term_bound hn 0 0 l ht (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn 1 1 zero_lt_one)
  · apply ae_of_all
    intro y
    simpa only [one_mul] using! (profile_limit hn (coord x y)).mul_const (f y)

theorem U_entropy_limit (hn : 0 < n) (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun t => entropy (round n) (U f t)) atTop (𝓝 0) := by
  let Q := fun r : ℝ => r * Real.log r
  let m := ∫ z, f z ∂round n
  have hc : Continuous Q := Real.continuous_mul_log
  obtain ⟨B,hB⟩ := (compact_shell n).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hc.continuousOn
  have hl : Tendsto (fun t => ∫ z, Q (U f t z) ∂round n) atTop
      (𝓝 (∫ _z, Q m ∂round n)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const C) ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (hc.comp (U_smooth hn hf ht).continuous).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      filter_upwards [round_support n] with z hz
      exact hC _ (abs_le.mp (Recovery.round_heatKernel_apply_abs_le (actual_heat_kernel hn)
        hf.continuous B (fun x hx => by rw [← Real.norm_eq_abs]; exact hB x hx) ht hz))
    · filter_upwards [round_support n] with z hz
      exact hc.continuousAt.tendsto.comp (U_limit hn hf.continuous hz)
  simp only [integral_const,probReal_univ,one_smul] at hl
  have hm : Tendsto (fun t => Q (∫ z, U f t z ∂round n)) atTop (𝓝 (Q m)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [U_mass hn hf.continuous ht]
  simpa only [sub_self] using! hl.sub hm

end YauGap.Entropy
