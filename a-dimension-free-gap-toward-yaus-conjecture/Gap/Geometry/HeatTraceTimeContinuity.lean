module

public import Gap.Geometry.HeatTraceComposition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Continuity of heat averages with a changing smooth input -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Recovery

variable {n : ℕ} {K : RoundKernel n} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem heat_integral_supported_continuous (hτ : IsProbabilityMeasure τ)
    (hSupport : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt (n : ℝ)) (hK : IsRoundHeatKernel K)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContinuousOn (fun r => ∫ x, heatApply K r g x ∂τ) (Ici (0 : ℝ)) := by
  let : IsProbabilityMeasure τ := hτ
  intro a ha
  let h := hK.2.2.2 g hg
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) _).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |g x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  have hC (r : ℝ) (hr : 0 ≤ r) : ContDiff ℝ ∞ (heatApply K r g) := by
    by_cases h0 : r = 0
    · have hZ : heatApply K 0 g = g := funext fun x => by simp [heatApply]
      simpa only [h0,hZ] using hg
    · exact h.2.1 r (lt_of_le_of_ne hr (Ne.symm h0))
  have hA' : ∀ᶠ r : ℝ in 𝓝[Ici (0 : ℝ)] a, r ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Amb n => M) ?_ ?_
      (integrable_const M) ?_
  · exact hA'.mono fun r hr => (hC r hr).continuous.aestronglyMeasurable
  · exact hA'.mono fun r hr => hSupport.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact round_heatKernel_apply_abs_le hK hg.continuous M hBound hr hx
  · apply hSupport.mono
    intro x hx
    have hMaps : MapsTo (fun r : ℝ => (r,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {z : Amb n | ‖z‖ = Real.sqrt n}) := fun r hr => ⟨hr,hx⟩
    exact h.1.comp (continuous_id.continuousOn.prodMk continuousOn_const) hMaps a ha

theorem round_heat_slices_contDiff (hK : IsRoundHeatKernel K)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 ≤ r) :
    ContDiff ℝ ∞ (heatApply K r g) := by
  by_cases h0 : r = 0
  · have hZ : heatApply K 0 g = g := funext fun x => by simp [heatApply]
    rw [h0,hZ]
    exact hg
  · exact (hK.2.2.2 g hg).2.1 r (lt_of_le_of_ne hr (Ne.symm h0))

theorem heat_moving_supported_integral_continuous (hn : 0 < n) (hτ : IsProbabilityMeasure τ)
    (hSupport : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt (n : ℝ)) (hK : IsRoundHeatKernel K)
    {T : ℝ} {g : ℝ → Amb n → ℝ}
    (hg : ∀ r ∈ Icc 0 T, ContDiff ℝ ∞ (g r))
    (hJoint : ContinuousOn (Function.uncurry g)
      (Icc 0 T ×ˢ {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)})) :
    ContinuousOn (fun r => ∫ x, heatApply K (T-r) (g r) x ∂τ) (Icc 0 T) := by
  let : IsProbabilityMeasure τ := hτ
  let S := {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}
  have hS : IsCompact S := by
    simpa only [S, sphere, dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hUC := (isCompact_Icc.prod hS).uniformContinuousOn_of_continuous hJoint
  intro a ha
  let F := fun r => ∫ x, heatApply K (T-r) (g r) x ∂τ
  let G := fun r => ∫ x, heatApply K (T-r) (g a) x ∂τ
  have hG : ContinuousOn G (Icc 0 T) :=
    (heat_integral_supported_continuous hτ hSupport hK (hg a ha)).comp
      (continuous_const.sub continuous_id).continuousOn
      (fun r (hr : r ∈ Icc 0 T) => sub_nonneg.mpr hr.2)
  have hD : Tendsto (fun r => F r - G r) (𝓝[Icc 0 T] a) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
    have hNear : ∀ᶠ r in 𝓝[Icc 0 T] a, dist r a < δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)
    have hI : ∀ᶠ r in 𝓝[Icc 0 T] a, r ∈ Icc 0 T := self_mem_nhdsWithin
    filter_upwards [hNear,hI] with r hr hri
    have hb (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |g r x - g a x| ≤ ε/2 := by
      have hd : dist (r,x) (a,x) < δ := by simpa only [dist_prod_same_right] using hr
      have hh := hδ' (r,x) (show (r,x) ∈ Icc 0 T ×ˢ S from ⟨hri,hx⟩)
        (a,x) (show (a,x) ∈ Icc 0 T ×ˢ S from ⟨ha,hx⟩) hd
      exact (by simpa only [Function.uncurry, Real.dist_eq] using hh.le)
    have hR : 0 ≤ T-r := sub_nonneg.mpr hri.2
    have hSub (x : Amb n) : heatApply K (T-r) (fun y => g r y - g a y) x =
        heatApply K (T-r) (g r) x - heatApply K (T-r) (g a) x := by
      by_cases hZ : T-r = 0
      · simp [heatApply, hZ]
      · exact heatApply_sub hn hK (hg r hri).continuous (hg a ha).continuous
          (lt_of_le_of_ne hR (Ne.symm hZ)) x
    have hi : Integrable (heatApply K (T-r) (g r)) τ :=
      (YauGap.Moving.memLp_roundSupport hSupport
        (round_heat_slices_contDiff hK (hg r hri) hR).continuous).integrable (by norm_num)
    have hj : Integrable (heatApply K (T-r) (g a)) τ :=
      (YauGap.Moving.memLp_roundSupport hSupport
        (round_heat_slices_contDiff hK (hg a ha) hR).continuous).integrable (by norm_num)
    change dist ((∫ x, heatApply K (T-r) (g r) x ∂τ) - ∫ x, heatApply K (T-r) (g a) x ∂τ) 0 < ε
    rw [← integral_sub hi hj]
    simp_rw [← hSub]
    rw [dist_zero_right]
    have hPoint : ∀ᵐ x ∂τ, ‖heatApply K (T-r) (fun y => g r y - g a y) x‖ ≤ ε/2 :=
      hSupport.mono fun x hx => by
        rw [Real.norm_eq_abs]
        exact round_heatKernel_apply_abs_le hK
          ((hg r hri).continuous.sub (hg a ha).continuous) (ε/2) hb hR hx
    exact (norm_integral_le_of_norm_le_const hPoint).trans_lt (by
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      linarith)
  have hSum := hD.add ((hG a ha).tendsto)
  have hEq : (fun r => F r - G r + G r) = F := funext fun r => sub_add_cancel (F r) (G r)
  change Tendsto F (𝓝[Icc 0 T] a) (𝓝 (F a))
  simpa only [hEq, zero_add, show G a = F a from rfl] using hSum

theorem heat_integral_stress_continuous (hA : IsStress τ A) (hK : IsRoundHeatKernel K)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContinuousOn (fun r => ∫ x, heatApply K r g x ∂τ) (Ici (0 : ℝ)) :=
  heat_integral_supported_continuous hA.1 hA.2.1 hK hg

theorem heat_moving_integral_continuous (hn : 0 < n) (hA : IsStress τ A) (hK : IsRoundHeatKernel K)
    {T : ℝ} {g : ℝ → Amb n → ℝ}
    (hg : ∀ r ∈ Icc 0 T, ContDiff ℝ ∞ (g r))
    (hJoint : ContinuousOn (Function.uncurry g)
      (Icc 0 T ×ˢ {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)})) :
    ContinuousOn (fun r => ∫ x, heatApply K (T-r) (g r) x ∂τ) (Icc 0 T) :=
  heat_moving_supported_integral_continuous hn hA.1 hA.2.1 hK hg hJoint

end YauGap.Geometry
