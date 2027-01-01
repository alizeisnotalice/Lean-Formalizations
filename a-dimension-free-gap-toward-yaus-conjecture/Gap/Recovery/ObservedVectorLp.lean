module

public import Gap.Recovery.PotentialHeatBand
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Moving Metric InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ}

theorem hilbert_Lp_normSq {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure α} (u : Lp H 2 μ) :
    ‖u‖^2 = ∫ x,‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A continuous vector profile converging to zero on a compact sphere
also converges to zero in the square observation norm for any finite
supported law. -/
theorem supported_vector_profile_tendsto_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure (Amb n)} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {U : ℝ → Amb n → H} (hU : Continuous (Function.uncurry U))
    (hZero : ∀ x, U 0 x = 0) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    let F := fun s => (memLp_roundSupport hμ
      (hU.comp (continuous_const (y := s) |>.prodMk continuous_id))).toLp (U s)
    Tendsto (fun k => F (r k)) atTop (𝓝 0) := by
  let F := fun s => (memLp_roundSupport hμ
    (hU.comp (continuous_const (y := s) |>.prodMk continuous_id))).toLp (U s)
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hRep (s : ℝ) : F s =ᵐ[μ] U s := MemLp.coeFn_toLp _
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ S) := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hU.continuousOn
  have hR : ∀ᶠ k in atTop, r k ∈ Icc (-1 : ℝ) 1 :=
    hr.eventually (mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      Ioo_subset_Icc_self)
  have hS : Tendsto (fun k => ∫ x, ‖U (r k) x‖^2 ∂μ) atTop (𝓝 (∫ _ : Amb n, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Amb n => M^2)
    · exact Eventually.of_forall fun k =>
        ((Lp.aestronglyMeasurable (F (r k))).congr (hRep (r k))).norm.pow 2
    · filter_upwards [hR] with k hk
      filter_upwards [hμ] with x hx
      have hp : (r k,x) ∈ Icc (-1 : ℝ) 1 ×ˢ S := ⟨hk,mem_sphere_zero_iff_norm.mpr hx⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hp) 2
    · exact integrable_const _
    · apply ae_of_all
      intro x
      have h : Continuous (fun s => U s x) := hU.comp (continuous_id.prodMk continuous_const)
      have h0 := ((h.continuousAt (x := 0)).tendsto.comp hr).norm.pow 2
      simpa only [Function.comp_apply,hZero,norm_zero,zero_pow two_ne_zero] using h0
  have hEq (k : ℕ) : (∫ x,‖U (r k) x‖^2 ∂μ) = ‖F (r k)‖^2 := by
    rw [hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hRep (r k)] with x hx
    change ‖U (r k) x‖^2 = ‖(F (r k)) x‖^2
    rw [hx]
  have hEq' :
      (fun k => ∫ x,‖U (r k) x‖^2 ∂μ) = fun k => ‖F (r k)‖^2 := funext hEq
  rw [hEq',integral_zero] at hS
  have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp hS
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h0

end YauGap.Recovery
