module

public import Gap.Endpoint.CommonOrderedObstacles
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set Moving
open scoped Topology

/-- The same positive time horizon works for the indicated truncation
in the common gradient, corrected tensor and volume-band estimates.
It is chosen solely from the fixed order parameters and fixed levels. -/
theorem common_order_horizon (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) {c C : ℝ} (hc : 0 < c) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 0) ∧ ∀ J,
      0 < T J ∧ T J ≤ 1/(J+1:ℝ) ∧ T J ≤ 1 ∧
      2*T J ≤ commonOrderUpperTime ε J ∧
      4*cutoffTime (T J) ≤ commonOrderUpperTime ε J ∧
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*(T J)^48 ≤ 1 ∧
      (2^57:ℝ)*Real.exp 1920000*(T J)^30 ≤ 1 ∧
      (768*C)*(2^196:ℝ)*(T J)^36 ≤ 1 ∧
      (10^9:ℝ)*9 ≤ -Real.log (T J) ∧ Real.log (768*C) ≤ 3*(-Real.log (T J)) ∧
      (2/3:ℝ)*((T J)^96/(commonOrderUpperTime ε J)^144) ≤ c/2 := by
  let F := 𝓝[>] (0:ℝ)
  have hN : Tendsto (fun t : ℝ => t) F (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t : ℝ in F, 0 < t := self_mem_nhdsWithin
  have hPow (N : ℕ) (hN₀ : N ≠ 0) (D : ℝ) :
      Tendsto (fun t : ℝ => D*t^N) F (𝓝 0) := by
    simpa only [zero_pow hN₀,mul_zero] using (hN.pow N).const_mul D
  have hLin : Tendsto (fun t : ℝ => 2*t) F (𝓝 0) := by
    simpa only [mul_zero] using hN.const_mul (2:ℝ)
  have hCut : Tendsto (fun t : ℝ => 4*cutoffTime t) F (𝓝 0) := by
    have ht := ((Real.continuousAt_rpow_const 0 (11/12) (Or.inr (by norm_num))).tendsto.comp hN).const_mul (4:ℝ)
    simpa only [Function.comp_apply,cutoffTime,Real.zero_rpow (by norm_num : (11/12:ℝ) ≠ 0),mul_zero] using ht
  have hLog : Tendsto (fun t : ℝ => Real.log t) F atBot := Real.tendsto_log_nhdsGT_zero
  have hx : ∀ J : ℕ, ∃ t : ℝ, 0 < t ∧ t ≤ 1/(J+1:ℝ) ∧ t ≤ 1 ∧
      2*t ≤ commonOrderUpperTime ε J ∧ 4*cutoffTime t ≤ commonOrderUpperTime ε J ∧
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 ∧
      (2^57:ℝ)*Real.exp 1920000*t^30 ≤ 1 ∧ (768*C)*(2^196:ℝ)*t^36 ≤ 1 ∧
      (10^9:ℝ)*9 ≤ -Real.log t ∧ Real.log (768*C) ≤ 3*(-Real.log t) ∧
      (2/3:ℝ)*(t^96/(commonOrderUpperTime ε J)^144) ≤ c/2 := by
    intro J
    let U := commonOrderUpperTime ε J
    have hU : 0 < U := commonOrderUpperTime_pos ε hε J
    have hTail := hPow 96 (by decide) ((2/3:ℝ)/U^144)
    have hTail₀ : ∀ᶠ t : ℝ in F, (2/3:ℝ)*(t^96/U^144) < c/2 := by
      refine (hTail.eventually_lt_const (half_pos hc)).mono fun t ht => ?_
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm (U^144)⁻¹, mul_left_comm] using ht
    have hN₁ : ∀ᶠ t : ℝ in F, t < 1/(J+1:ℝ) := hN.eventually_lt_const (by positivity)
    have hT₁ : ∀ᶠ t : ℝ in F, t < 1 := hN.eventually_lt_const zero_lt_one
    have hStable : ∀ᶠ t : ℝ in F, 0 < t ∧ t ≤ 1/(J+1:ℝ) ∧ t ≤ 1 ∧
        2*t ≤ U ∧ 4*cutoffTime t ≤ U ∧
        (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1 ∧
        (2^57:ℝ)*Real.exp 1920000*t^30 ≤ 1 ∧ (768*C)*(2^196:ℝ)*t^36 ≤ 1 ∧
        (10^9:ℝ)*9 ≤ -Real.log t ∧ Real.log (768*C) ≤ 3*(-Real.log t) ∧
        (2/3:ℝ)*(t^96/U^144) ≤ c/2 := by
      filter_upwards [hPos,hN₁,hT₁,hLin.eventually_lt_const hU,hCut.eventually_lt_const hU,
        (hPow 48 (by decide) ((1536*C)*Real.exp 1920000*(2^52:ℝ))).eventually_lt_const zero_lt_one,
        (hPow 30 (by decide) ((2^57:ℝ)*Real.exp 1920000)).eventually_lt_const zero_lt_one,
        (hPow 36 (by decide) ((768*C)*(2^196:ℝ))).eventually_lt_const zero_lt_one,
        hLog.eventually_le_atBot (-((10^9:ℝ)*9)),hLog.eventually_le_atBot (-(Real.log (768*C))/3),
        hTail₀] with t ht ht₁ ht₂ hLin₁ hCut₁ h48 h30 h36 hL₁ hL₂ hTail₁
      exact ⟨ht,ht₁.le,ht₂.le,hLin₁.le,hCut₁.le,h48.le,h30.le,h36.le,
        by linarith only [hL₁],by linarith only [hL₂],hTail₁.le⟩
    exact hStable.exists
  choose T hT using hx
  exact ⟨T,squeeze_zero (fun J => (hT J).1.le) (fun J => (hT J).2.1)
    tendsto_one_div_add_atTop_nhds_zero_nat,hT⟩

end YauGap.Endpoint
