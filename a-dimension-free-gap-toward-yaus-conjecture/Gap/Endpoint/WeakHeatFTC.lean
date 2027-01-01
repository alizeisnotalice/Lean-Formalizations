module

public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory Heat Selection
open scoped Topology ContDiff ENNReal

variable {n : ℕ}

/-- Time differentiation of the actual round heat kernel against L¹ data,
locally away from zero heat time. -/
theorem round_flow_deriv_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Integrable f (round n)) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (fun r => flow 0 (round n) f r x) (flow 1 (round n) f t x) t := by
  let F (a : ℕ) (v : ℝ) (y : Amb n) := series n a 0 v (coord x y) * f y
  let M := ∑' l, majorant n 3 1 (t/2) l
  have hc (a : ℕ) {v : ℝ} (hv : 0 < v) :
      Continuous (fun y : Amb n => series n a 0 v (coord x y)) :=
    (series_smooth hn a 0 hv).continuous.comp (coord_smooth x).continuous
  have hm : ∀ᶠ v in 𝓝 t, AEStronglyMeasurable (F 0 v) (round n) :=
    (lt_mem_nhds ht).mono fun _ hv => (hc 0 hv).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb : ∀ᵐ y ∂round n, ∀ v ∈ Ioi (t/2), ‖F 1 v y‖ ≤ M * ‖f y‖ := by
    filter_upwards [round_support n] with y hy
    intro v hv
    have hr := coord_range hn hx hy
    have hv' := (half_pos ht).trans (mem_Ioi.mp hv)
    simp only [F,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (summable_term hn 1 0 hv' (coord x y)).norm).trans
    exact (summable_term hn 1 0 hv' (coord x y)).norm.tsum_le_tsum
      (fun l => term_bound hn 1 0 l (mem_Ioi.mp hv).le (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn _ _ (half_pos ht))
  have hd : ∀ᵐ y ∂round n, ∀ v ∈ Ioi (t/2), HasDerivAt (fun r => F 0 r y) (F 1 v y) v :=
    ae_of_all _ fun y v hv => (series_deriv_t hn 0 0 ((half_pos ht).trans hv) _).mul_const _
  obtain ⟨C,hC⟩ := Moving.norm_ae_bounded_round (round_support n) (hc 0 ht).continuousOn
  have hInt : Integrable (F 0 t) (round n) :=
    hf.bdd_mul (hc 0 ht).aestronglyMeasurable hC
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self ht))
    hm hInt ((hc 1 ht).aestronglyMeasurable.mul hf.aestronglyMeasurable) hb
    (hf.norm.const_mul _) hd).2

theorem round_heat_apply_integrable_deriv_laplacian (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f H : Amb n → ℝ} (hf : Integrable f (round n)) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n)
    (hWeak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ y, f y * lapS g y ∂round n) = ∫ y, H y * g y ∂round n) :
    HasDerivAt (fun s => heatApply (Heat.kernel n) s f x)
      (heatApply (Heat.kernel n) t H x) t := by
  have hh := round_flow_deriv_integrable hn ht hf hx
  have heq : flow 1 (round n) f t x = heatApply (Heat.kernel n) t H x := by
    rw [heatApply,ite_eq_right ht.ne']
    calc
      _ = ∫ y, f y * lapS (Heat.kernel n t x) y ∂round n := by
        apply integral_congr_ae
        filter_upwards [round_support n] with y hy
        rw [(kernel_heat hn hx hy ht).unique (series_deriv_t hn 0 0 ht _),mul_comm]
      _ = ∫ y, H y * Heat.kernel n t x y ∂round n := hWeak _ (kernel_slice hn ht x)
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [← heq]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact congrFun (heatApply_eq hs f) x

theorem round_heat_apply_continuousOn_pos (hn : 0 < n) {f : Amb n → ℝ}
    (hf : Integrable f (round n)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ContinuousOn (fun s => heatApply (Heat.kernel n) s f x) (Ioi 0) := by
  intro t ht
  have h₀ := (round_flow_deriv_integrable hn ht hf hx).continuousAt
  exact (h₀.congr (by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (congrFun (heatApply_eq hs f) x).symm)).continuousWithinAt

/-- Weak Laplacian pairing implies the exact heat primitive identity on
every positive closed time window. This applies to the L¹ gradient-square
source from bounded weak marker profiles. -/
theorem round_heat_weak_FTC (hn : 0 < n) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    {f H : Amb n → ℝ} (hf : Integrable f (round n)) (hH : Integrable H (round n))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hWeak : ∀ g : Amb n → ℝ, ContDiff ℝ ∞ g →
      (∫ y, f y * lapS g y ∂round n) = ∫ y, H y * g y ∂round n) :
    (∫ s in r..t, heatApply (Heat.kernel n) s H x) =
      heatApply (Heat.kernel n) t f x - heatApply (Heat.kernel n) r f x := by
  have hsub : Icc r t ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans_le hs.1
  have hf' := (round_heat_apply_continuousOn_pos hn hf hx).mono hsub
  have hH' := (round_heat_apply_continuousOn_pos hn hH hx).mono hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt hf'
    (fun s hs => round_heat_apply_integrable_deriv_laplacian hn (hr.trans hs.1) hf hx hWeak)
    (hH'.intervalIntegrable_of_Icc hrt)

end YauGap.Endpoint
