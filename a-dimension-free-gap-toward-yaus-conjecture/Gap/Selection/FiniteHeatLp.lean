module

public import Gap.Geometry.HeatTraceLp
public import Gap.Geometry.HeatTraceComposition

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ} {τ : Measure (Amb n)} [IsFiniteMeasure τ] {K : RoundKernel n}
  {f : Amb n → ℝ}

/-- Canonical L² representatives of the smooth heat traces on the original
possibly singular stress law. -/
def finiteHeatLp (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) : Lp ℝ 2 τ :=
  if ht : 0 < t then
    (memLp_roundSupport hτ ((hK.2.2.2 f hf).2.1 t ht).continuous).toLp (heatApply K t f)
  else (memLp_roundSupport hτ hf.continuous).toLp f

theorem finiteHeatLp_ae (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) :
    finiteHeatLp hτ hK hf t =ᵐ[τ] heatApply K t f := by
  unfold finiteHeatLp
  split_ifs with hp
  · exact MemLp.coeFn_toLp _
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    have hZero : heatApply K 0 f = f := by funext x; simp [heatApply]
    rw [hZero]
    exact MemLp.coeFn_toLp _

theorem finiteHeatLp_continuous_at_zero (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) :
    ContinuousWithinAt (finiteHeatLp hτ hK hf) (Ici 0) 0 := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt (n : ℝ))).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |f x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  have hu := hK.2.2.2 f hf
  have hEvent : ∀ᶠ t : ℝ in 𝓝[Ici (0 : ℝ)] 0, t ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
  apply lp_tendsto_of_pointwise_bounded τ _ _ (fun t => heatApply K t f) (f) (2 * M)
  · exact hEvent.mono fun t ht => finiteHeatLp_ae hτ hK hf ht
  · have hZero : heatApply K 0 f = f := by funext x; simp [heatApply]
    simpa only [hZero] using finiteHeatLp_ae hτ hK hf (t := 0) le_rfl
  · filter_upwards [hEvent] with t ht
    exact hτ.mono fun x hx => by
      calc
        |heatApply K t f x - f x| ≤ |heatApply K t f x| + |f x| := by
          simpa using abs_sub_le (heatApply K t f x) 0 (f x)
        _ ≤ M + M := add_le_add (round_heatKernel_apply_abs_le hK hf.continuous M hBound ht hx)
          (hBound x hx)
        _ = 2 * M := by ring
  · apply hτ.mono
    intro x hx
    have hcont := hu.1.comp (continuous_id.continuousOn.prodMk continuousOn_const)
      (show MapsTo (fun t : ℝ => (t,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) from fun t ht => ⟨ht, hx⟩)
    have hh := hcont 0 (mem_Ici.mpr le_rfl)
    change Tendsto (fun t => heatApply K t f x) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (heatApply K 0 f x)) at hh
    have hZero : heatApply K 0 f x = f x := by simp [heatApply]
    rwa [hZero] at hh

end YauGap.Selection
