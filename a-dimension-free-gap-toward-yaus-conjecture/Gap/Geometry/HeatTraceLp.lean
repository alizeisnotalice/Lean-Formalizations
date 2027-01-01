module

public import Gap.Geometry.HeatTraceKernel
public import Gap.Recovery.RoundClassicalHeat
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Canonical singular trace representatives and short-time comparison -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {K : RoundKernel n}
  {f : Amb n → ℝ}

/-- Canonical L² representatives of the smooth heat traces on the original
possibly singular stress law. -/
def stressHeatLp (hA : IsStress τ A) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) : Lp ℝ 2 τ :=
  let : IsProbabilityMeasure τ := hA.1
  if ht : 0 < t then
    (memLp_roundSupport hA.2.1 ((hK.2.2.2 f hf).2.1 t ht).continuous).toLp (heatApply K t f)
  else (memLp_roundSupport hA.2.1 hf.continuous).toLp f

theorem stressHeatLp_ae (hA : IsStress τ A) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) :
    stressHeatLp hA hK hf t =ᵐ[τ] heatApply K t f := by
  unfold stressHeatLp
  split_ifs with hp
  · exact MemLp.coeFn_toLp _
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) ht
    subst t
    have hZero : heatApply K 0 f = f := by funext x; simp [heatApply]
    rw [hZero]
    exact MemLp.coeFn_toLp _

theorem stressHeatLp_continuous_at_zero (hA : IsStress τ A) (hK : IsRoundHeatKernel K)
    (hf : ContDiff ℝ ∞ f) :
    ContinuousWithinAt (stressHeatLp hA hK hf) (Ici 0) 0 := by
  let : IsProbabilityMeasure τ := hA.1
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt (n : ℝ))).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : |f x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  have hu := hK.2.2.2 f hf
  have hEvent : ∀ᶠ t : ℝ in 𝓝[Ici (0 : ℝ)] 0, t ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
  apply lp_tendsto_of_pointwise_bounded τ _ _ (fun t => heatApply K t f) (f) (2 * M)
  · exact hEvent.mono fun t ht => stressHeatLp_ae hA hK hf ht
  · have hZero : heatApply K 0 f = f := by funext x; simp [heatApply]
    simpa only [hZero] using stressHeatLp_ae hA hK hf (t := 0) le_rfl
  · filter_upwards [hEvent] with t ht
    exact hA.2.1.mono fun x hx => by
      calc
        |heatApply K t f x - f x| ≤ |heatApply K t f x| + |f x| := by
          simpa using abs_sub_le (heatApply K t f x) 0 (f x)
        _ ≤ M + M := add_le_add (round_heatKernel_apply_abs_le hK hf.continuous M hBound ht hx)
          (hBound x hx)
        _ = 2 * M := by ring
  · apply hA.2.1.mono
    intro x hx
    have hcont := hu.1.comp (continuous_id.continuousOn.prodMk continuousOn_const)
      (show MapsTo (fun t : ℝ => (t,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {y | ‖y‖ = Real.sqrt (n : ℝ)}) from fun t ht => ⟨ht, hx⟩)
    have hh := hcont 0 (mem_Ici.mpr le_rfl)
    change Tendsto (fun t => heatApply K t f x) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (heatApply K 0 f x)) at hh
    have hZero : heatApply K 0 f x = f x := by simp [heatApply]
    rwa [hZero] at hh

/-- The short-time trace bound for the literal scalar heat integral. The
analytic inputs are the same-time semigroup composition, the round
short-time estimate, and the (t^{-1/2}) transported density bound. -/
theorem scalar_heat_trace_difference (hn : 0 < n) (hA : IsStress τ A)
    (hK : IsRoundHeatKernel K) (hf : ContDiff ℝ ∞ f) {D : ℝ} (hD : 0 ≤ D)
    (hDensity : ∀ t > 0, t ≤ 1 → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, K t x y ∂τ) ≤ D / Real.sqrt t)
    (hCompose : ∀ t > 0, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      heatApply K t (fun y => f y - heatApply K t f y) x =
        heatApply K t f x - heatApply K (2 * t) f x)
    (hRoundStep : ∀ t > 0, t ≤ 1 → (∫ x, (f x - heatApply K t f x) ^ 2 ∂round n) ≤
      2 * t * ∫ x, ‖gradS f x‖ ^ 2 ∂round n)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖stressHeatLp hA hK hf 0 - stressHeatLp hA hK hf t‖ ≤
      Real.sqrt (2 * D * (∫ x, ‖gradS f x‖ ^ 2 ∂round n)) *
        t ^ (1 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) := by
  let u := stressHeatLp hA hK hf
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hct := stressHeatLp_continuous_at_zero hA hK hf
  have hzero (r : ℝ) (hr : 0 < r) (_ : r ≤ 1) :
      Tendsto (fun k : ℕ => u (r / 2 ^ k)) atTop (𝓝 (u 0)) := by
    have ha : Tendsto (fun k : ℕ => r / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    exact (show Tendsto u (𝓝[Ici (0 : ℝ)] 0) (𝓝 (u 0)) from hct).comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha, Eventually.of_forall fun k => mem_Ici.mpr (by positivity)⟩)
  have hStep (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      ‖u r - u (2 * r)‖ ≤ Real.sqrt (2 * D * E) * r ^ (1 / 4 : ℝ) := by
    let F := fun y => f y - heatApply K r f y
    have hF : ContDiff ℝ ∞ F := hf.sub ((hK.2.2.2 f hf).2.1 r hr)
    have h2r : 0 ≤ 2 * r := by positivity
    have hLs : (∫ x, (u r - u (2 * r)) x ^ 2 ∂τ) = ∫ x, heatApply K r F x ^ 2 ∂τ := by
      apply integral_congr_ae
      filter_upwards [stressHeatLp_ae hA hK hf hr.le, stressHeatLp_ae hA hK hf h2r,
        Lp.coeFn_sub (u r) (u (2 * r)), hA.2.1] with x hx hy hsub hs
      change u r x = _ at hx
      change u (2 * r) x = _ at hy
      rw [hsub, Pi.sub_apply, hx, hy, hCompose r hr x hs]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [real_Lp_normSq, hLs]
    have hb := scalar_heat_trace_smoothing hn hA hK hr (hDensity r hr hr1) hF
    have hD₀ : 0 ≤ D / Real.sqrt r := div_nonneg hD (Real.sqrt_nonneg _)
    have hdif : (∫ x, F x ^ 2 ∂round n) ≤ 2 * r * E := hRoundStep r hr hr1
    apply hb.trans ((mul_le_mul_of_nonneg_left hdif hD₀).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast hr.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have hr2 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr.le
    have hRn := (Real.sqrt_pos.2 hr).ne'
    rw [← hr2]
    field_simp
    rw [Real.sq_sqrt (sq_nonneg (Real.sqrt r))]
  exact heat_trace_norm_of_double_step (Real.sqrt_nonneg _) hzero hStep ht ht1

end YauGap.Geometry
