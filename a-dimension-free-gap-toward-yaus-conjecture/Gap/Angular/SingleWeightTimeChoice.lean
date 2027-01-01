module

public import Gap.Moving.Scale

open Filter Set
open scoped Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving

/-- One positive outer time suffices for the physical single-weight
estimates and the original short-time cutoff, uniformly in all sample data. -/
theorem exists_single_weight_short_time {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      T ≤ 1 ∧ 2*T ≤ ε^2/32 ∧ 4*cutoffTime T ≤ ε^2/32 ∧
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 ∧
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 ∧
      (768*C)*(2^196:ℝ)*T^36 ≤ 1 ∧
      (10^9:ℝ)*9 ≤ -Real.log T ∧ Real.log (1536*C) ≤ 3*(-Real.log T) := by
  have hU : 0 < ε^2/32 := by positivity
  have hg₁ : ContinuousAt (fun t : ℝ => 2*t) 0 := (continuous_const.mul continuous_id).continuousAt
  have hg₂ : ContinuousAt (fun t : ℝ => 4*cutoffTime t) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num)))
  have hg₃ : ContinuousAt (fun t : ℝ => (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48) 0 :=
    continuousAt_const.mul (continuous_id.pow 48).continuousAt
  have hg₄ : ContinuousAt (fun t : ℝ => (2^57:ℝ)*Real.exp 1920000*t^30) 0 :=
    continuousAt_const.mul (continuous_id.pow 30).continuousAt
  have hg₅ : ContinuousAt (fun t : ℝ => (768*C)*(2^196:ℝ)*t^36) 0 :=
    continuousAt_const.mul (continuous_id.pow 36).continuousAt
  have h₁ := hg₁.eventually_lt (g := fun _ => ε^2/32) continuousAt_const (by simpa using hU)
  have h₂ := hg₂.eventually_lt (g := fun _ => ε^2/32) continuousAt_const (by
    change 4*(0:ℝ)^(11/12:ℝ) < ε^2/32
    rw [Real.zero_rpow (by norm_num : (11/12:ℝ) ≠ 0),mul_zero]
    exact hU)
  have h₃ := hg₃.eventually_lt (g := fun _ => (1:ℝ)) continuousAt_const (by simp)
  have h₄ := hg₄.eventually_lt (g := fun _ => (1:ℝ)) continuousAt_const (by simp)
  have h₅ := hg₅.eventually_lt (g := fun _ => (1:ℝ)) continuousAt_const (by simp)
  let a := max ((10^9:ℝ)*9) (Real.log (1536*C)/3)
  have h₆ : ∀ᶠ t : ℝ in 𝓝 0, t < Real.exp (-a) := gt_mem_nhds (Real.exp_pos _)
  have he : ∀ᶠ t : ℝ in 𝓝 0, 2*t < ε^2/32 ∧ 4*cutoffTime t < ε^2/32 ∧
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*t^48 < 1 ∧
      (2^57:ℝ)*Real.exp 1920000*t^30 < 1 ∧ (768*C)*(2^196:ℝ)*t^36 < 1 ∧ t < Real.exp (-a) := by
    filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆] with t h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨δ,hδ,hδE⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (δ/2),lt_min zero_lt_one (by positivity),?_⟩
  intro T hT hL
  have hLT : T < δ := (hL.trans (min_le_right _ _)).trans_lt (by linarith only [hδ])
  have hNear : dist T 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hT]; exact hLT
  obtain ⟨ht₁,ht₂,ht₃,ht₄,ht₅,ht₆⟩ := hδE hNear
  have htLog : Real.log T ≤ -a := (Real.log_le_iff_le_exp hT).2 ht₆.le
  refine ⟨hL.trans (min_le_left _ _),ht₁.le,ht₂.le,ht₃.le,ht₄.le,ht₅.le,?_⟩
  have hFirst : (10^9:ℝ)*9 ≤ a := le_max_left _ _
  have hSecond : Real.log (1536*C)/3 ≤ a := le_max_right _ _
  exact ⟨by linarith only [hFirst,htLog],by linarith only [hSecond,htLog]⟩

end YauGap.Geometry
