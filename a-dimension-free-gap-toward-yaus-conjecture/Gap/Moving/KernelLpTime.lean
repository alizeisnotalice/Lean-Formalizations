module

public import Gap.Moving.KernelWeightedTime
public import Gap.Moving.LpFiberConvergence
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {τ : Measure (Amb n)} [IsFiniteMeasure τ] {x : Amb n}

theorem heatKernel_memLp (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (x : Amb n) :
    MemLp (kernel n t x) 2 τ :=
  memLp_roundSupport hτ ((series_smooth hn 0 0 ht).continuous.comp (coord_smooth x).continuous)

def heatKernelLp (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (x : Amb n) (t : ℝ) : Lp ℝ 2 τ :=
  (heatKernel_memLp hn (ha.trans_le (le_max_left a t)) hτ x).toLp (kernel n (max a t) x)

theorem heatKernelLp_ae (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (x : Amb n) (t : ℝ) :
    heatKernelLp hn ha hτ x t =ᵐ[τ] kernel n (max a t) x :=
  (heatKernel_memLp hn (ha.trans_le (le_max_left a t)) hτ x).coeFn_toLp

theorem heatKernelLap_memLp (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (x : Amb n) :
    MemLp (lapS (kernel n t x)) 2 τ := by
  have hk : ContDiff ℝ ∞ (kernel n t x) := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  exact memLp_roundSupport hτ (YauGap.Geometry.contDiff_lapS hk).continuous

theorem exists_kernel_time_deriv_bound (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (hx : ‖x‖ = Real.sqrt n) :
    ∃ C ≥ 0, ∀ y : Amb n, ‖y‖ = Real.sqrt n → ∀ r ≥ a,
      ‖deriv (fun s => kernel n s x y) r‖ ≤ C := by
  let C := 1 + ‖∑' l, majorant n 3 1 a l‖
  refine ⟨C, by positivity, fun y hy r hr => ?_⟩
  have hpos := ha.trans_le hr
  have hco := coord_range hn hx hy
  rw [(kernel_heat hn hx hy hpos).deriv]
  change ‖lapS (profile n r ∘ coord x) y‖ ≤ _
  rw [profile_equation hn hx hy hpos]
  apply (norm_tsum_le_tsum_norm (summable_term hn 1 0 hpos (coord x y)).norm).trans
  apply ((summable_term hn 1 0 hpos (coord x y)).norm.tsum_le_tsum
    (fun l => term_bound (R := 1) hn 1 0 l hr (by rw [abs_of_nonneg hco.1]; exact hco.2))
    (majorant_summable hn _ _ ha)).trans
  exact (Real.le_norm_self _).trans (le_add_of_nonneg_left zero_le_one)

/-- Positive-time differentiation of the genuine scalar heat kernel as an
actual L² vector under any finite measure supported on the round sphere. -/
theorem heatKernelLp_hasDerivAt (hn : 0 < n) {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (heatKernelLp hn ha hτ x)
      ((heatKernelLap_memLp hn (ha.trans hat) hτ x).toLp (lapS (kernel n t x))) t := by
  let F := heatKernelLp hn ha hτ x
  let g := (heatKernelLap_memLp hn (ha.trans hat) hτ x).toLp (lapS (kernel n t x))
  change HasDerivAt F g t
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hat)))
  let r := fun j : ℕ => s (j+N)
  have hr (j : ℕ) : a < r j := hN _ (Nat.le_add_left _ _)
  have hrt : Tendsto r atTop (𝓝[≠] t) := hs.comp (tendsto_add_atTop_nat N)
  refine ⟨(·+N), ?_⟩
  obtain ⟨C,hC,hCb⟩ := exists_kernel_time_deriv_bound hn ha hx
  let d := (memLp_const (μ := τ) (p := 2) C).toLp (fun _ => C)
  have hda : d =ᵐ[τ] (fun _ => C) := (memLp_const C).coeFn_toLp
  have hF (s' : ℝ) (hs' : a ≤ s') : F s' =ᵐ[τ] kernel n s' x := by
    simpa only [F,max_eq_right hs'] using heatKernelLp_ae hn ha hτ x s'
  have hrepr (j : ℕ) : slope F t (r j) =ᵐ[τ] fun y => slope (fun v => kernel n v x y) t (r j) := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (r j-t)⁻¹ (F (r j)-F t), Lp.coeFn_sub (F (r j)) (F t),
      hF (r j) (hr j).le, hF t hat.le] with y hsm hsub h₁ h₂
    rw [hsm]
    change (r j-t)⁻¹ * ((F (r j)-F t) y) = _
    rw [hsub]
    change (r j-t)⁻¹ * (F (r j) y - F t y) = _
    rw [h₁,h₂,slope_def_field,div_eq_inv_mul]
  apply tendsto_Lp2_of_ae_domination (d := d)
  · intro j
    filter_upwards [hrepr j,hda,hτ] with y hrep hd hy
    change ‖slope F t (r j) y‖ ≤ ‖d y‖
    rw [hrep,hd,Real.norm_eq_abs C,abs_of_nonneg hC]
    let K := fun s => kernel n s x y
    have hL := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := K) (fun v hv => (kernel_heat hn hx hy (ha.trans_le hv)).differentiableAt)
      (fun v hv => hCb y hy v hv) (convex_Ici a) hat.le (hr j).le
    by_cases hj : r j = t
    · rw [hj,slope_same,norm_zero]
      exact hC
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hj))]
    exact hL
  · have hJ : ∀ᵐ y ∂τ, ∀ j, slope F t (r j) y = slope (fun v => kernel n v x y) t (r j) :=
      ae_all_iff.mpr hrepr
    have hg : g =ᵐ[τ] lapS (kernel n t x) :=
      (heatKernelLap_memLp hn (ha.trans hat) hτ x).coeFn_toLp
    filter_upwards [hJ,hg,hτ] with y hj hy hys
    change Tendsto (fun j => slope F t (r j) y) atTop (𝓝 (g y))
    simp only [hj,hy]
    exact (kernel_heat hn hx hys (ha.trans hat)).tendsto_slope.comp hrt

end YauGap.Moving
