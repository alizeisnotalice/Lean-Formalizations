module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set
open scoped Topology

/-- The last limit in the charge detector. A detector tolerance is fixed
first, the heat fraction interval is then fixed, and only then is the
input taken to its limit. This applies to the one global mass in (M:29). -/
theorem tendsto_mass_of_clipped_detection {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (mass loss : ℕ → ℝ) (escape : ℝ → ℝ → ℕ → ℝ)
    (hNonneg : ∀ k, 0 ≤ mass k) (hLoss : Tendsto loss atTop (𝓝 0))
    (hEscapeBound : ∀ γ ∈ Ioo 0 (1:ℝ), ∀ h ∈ Ioo 0 (1/8 : ℝ),
      IsBoundedUnder (· ≤ ·) atTop (escape γ h))
    (hEscape : ∀ γ ∈ Ioo 0 (1:ℝ),
      Tendsto (fun h => limsup (escape γ h) atTop) (𝓝[>] 0) (𝓝 0))
    (hDetect : ∀ γ ∈ Ioo 0 (1:ℝ), ∀ h ∈ Ioo 0 (1/8 : ℝ), ∀ᶠ k in atTop,
      c*mass k ≤ C*γ+C*h^(49/200 : ℝ)+loss k+c*escape γ h k) :
    Tendsto mass atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun z hz => Eventually.of_forall fun k => hz.trans_le (hNonneg k),?_⟩
  intro z hz
  let a := c*z
  have ha : 0 < a := mul_pos hc hz
  let γ := min (1/2) (a/(8*(C+1)))
  have hγ : γ ∈ Ioo 0 (1:ℝ) := ⟨lt_min (by norm_num) (div_pos ha (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hγB : C*γ ≤ a/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*(C+1))).1 (min_le_right (1/2) (a/(8*(C+1))))
    nlinarith only [hh,hγ.1.le]
  have hPosTime : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hUpperTime : ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1/8 :=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (gt_mem_nhds (by norm_num))
  have hDecay : Tendsto (fun h : ℝ => C*h^(49/200 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (49/200 : ℝ) (Or.inr (by norm_num))).tendsto.const_mul C
    rw [Real.zero_rpow (by norm_num : (49/200 : ℝ) ≠ 0),mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^(49/200 : ℝ) < a/8 :=
    hDecay.eventually (gt_mem_nhds (by positivity))
  have hLim : ∀ᶠ h in 𝓝[>] (0:ℝ), limsup (escape γ h) atTop < z/8 :=
    (hEscape γ hγ).eventually (gt_mem_nhds (by positivity))
  obtain ⟨h,hh₀,hh₁,hhD,hhL⟩ := (hPosTime.and (hUpperTime.and (hSmall.and hLim))).exists
  have hh : h ∈ Ioo (0:ℝ) (1/8) := ⟨hh₀,hh₁⟩
  have he := eventually_lt_of_limsup_lt hhL (hEscapeBound γ hγ h hh)
  have hl : ∀ᶠ k in atTop, loss k < a/8 := hLoss.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hDetect γ hγ h hh,he,hl] with k hk hek hlk
  have hm := mul_lt_mul_of_pos_left hek hc
  apply (mul_lt_mul_iff_right₀ hc).1
  dsimp only [a] at hγB hhD hlk
  linarith only [hk,hγB,hhD,hlk,hm,ha]

end YauGap.Recovery
