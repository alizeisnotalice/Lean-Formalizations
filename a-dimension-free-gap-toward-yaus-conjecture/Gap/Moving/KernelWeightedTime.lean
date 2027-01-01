module

public import Gap.Core.Heat
public import Gap.Moving.SobolevOperators

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat

variable {n : ℕ} {τ : Measure (Amb n)} {f : Amb n → ℝ} {x : Amb n} {t : ℝ}

/-- Differentiation of scalar round heat against an arbitrary integrable
density. This applies to the weak obstacle weight. -/
theorem heat_integral_hasDerivAt (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (hf : Integrable f τ) :
    HasDerivAt (fun r => ∫ y, kernel n r x y * f y ∂τ)
      (∫ y, lapS (kernel n t x) y * f y ∂τ) t := by
  let F (j : ℕ) (v : ℝ) (y : Amb n) := series n j 0 v (coord x y) * f y
  let C := ∑' l, majorant n 3 1 (t/2) l
  have hs (j : ℕ) {v : ℝ} (hv : 0 < v) :
      Continuous (fun y => series n j 0 v (coord x y)) :=
    (series_smooth hn j 0 hv).continuous.comp (coord_smooth x).continuous
  have hm : ∀ᶠ v in 𝓝 t, AEStronglyMeasurable (F 0 v) τ :=
    (lt_mem_nhds ht).mono fun _ hv => (hs 0 hv).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb : ∀ᵐ y ∂τ, ∀ v ∈ Ioi (t/2), ‖F 1 v y‖ ≤ C * ‖f y‖ := by
    filter_upwards [hτ] with y hy
    intro v hv
    have hr := coord_range hn hx hy
    have hv' := (half_pos ht).trans (mem_Ioi.mp hv)
    simp only [F,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_tsum_le_tsum_norm (summable_term hn 1 0 hv' (coord x y)).norm).trans
    exact (summable_term hn 1 0 hv' (coord x y)).norm.tsum_le_tsum
      (fun l => term_bound hn 1 0 l (mem_Ioi.mp hv).le (by rw [abs_of_nonneg hr.1]; exact hr.2))
      (majorant_summable hn _ _ (half_pos ht))
  have hd : ∀ᵐ y ∂τ, ∀ v ∈ Ioi (t/2), HasDerivAt (fun r => F 0 r y) (F 1 v y) v :=
    ae_of_all _ fun y v hv => (series_deriv_t hn 0 0 ((half_pos ht).trans hv) _).mul_const _
  obtain ⟨B, hB⟩ := norm_ae_bounded_round hτ (hs 0 ht).continuousOn
  have hFi : Integrable (F 0 t) τ := hf.bdd_mul (hs 0 ht).aestronglyMeasurable hB
  have hFd : AEStronglyMeasurable (F 1 t) τ := (hs 1 ht).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (half_lt_self ht)) hm hFi hFd hb (hf.norm.const_mul C) hd).2
  have he : (∫ y, F 1 t y ∂τ) = ∫ y, lapS (kernel n t x) y * f y ∂τ := by
    apply integral_congr_ae
    filter_upwards [hτ] with y hy
    change series n 1 0 t (coord x y) * f y = lapS (profile n t ∘ coord x) y * f y
    rw [profile_equation hn hx hy ht]
  rwa [he] at hderiv

end YauGap.Moving
