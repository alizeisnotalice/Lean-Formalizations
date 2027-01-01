module

public import Gap.Angular.WeakOuterHOne

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem round_weighted_sq_tendsto {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℕ → Amb n → F} {g : Amb n → F}
    (hf : ∀ j, MemLp (f j) 2 (round n)) (hg : MemLp g 2 (round n))
    (hErr : Tendsto (fun j ↦ ∫ x, ‖f j x-g x‖^2 ∂round n) atTop (𝓝 0))
    {w : Amb n → ℝ} (hw : Continuous w) :
    Tendsto (fun j ↦ ∫ x, w x*‖f j x‖^2 ∂round n) atTop (𝓝 (∫ x, w x*‖g x‖^2 ∂round n)) := by
  let μ := round n
  let u j := (hf j).toLp (f j)
  let v := hg.toLp g
  have hu : Tendsto u atTop (𝓝 v) := tendsto_toLp_of_norm_sq_difference hf hg hErr
  let B x := w x • ContinuousLinearMap.id ℝ F
  have hB : Continuous B := hw.smul continuous_const
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hB.continuousOn
  let T := max C 0
  have hT : 0 ≤ T := le_max_right _ _
  have hBT : ∀ᵐ x ∂μ, ‖B x‖ ≤ T := hC.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have h := tendsto_weighted_inner_coeff (fun _ ↦ aestronglyMeasurable_const (b := (0 : ℝ)))
      (aestronglyMeasurable_const (b := (0 : ℝ)))
      (ae_of_all _ fun _ ↦ tendsto_const_nhds) (continuous_const (y := (1 : ℝ)))
      zero_le_one (fun _ ↦ by norm_num) B hB.aestronglyMeasurable hT hBT hu hu
  have he (z : Lp F 2 μ) (a : Amb n → F) (hz : z =ᵐ[μ] a) :
      (∫ x, ⟪B x (z x),z x⟫_ℝ ∂μ) = ∫ x,w x*‖a x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    change ⟪(w x) • z x,z x⟫_ℝ = _
    rw [hx,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change Tendsto (fun j ↦ ∫ x, (1 : ℝ)*⟪B x (u j x),u j x⟫_ℝ ∂μ) atTop
    (𝓝 (∫ x, (1 : ℝ)*⟪B x (v x),v x⟫_ℝ ∂μ)) at h
  have heF (j : ℕ) := he (u j) (f j) (hf j).coeFn_toLp
  simpa only [one_mul,heF,he v g hg.coeFn_toLp] using h

end YauGap.Geometry
