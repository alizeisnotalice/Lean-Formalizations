module

public import Gap.Angular.SingleWeightTimeChoice
public import Gap.Endpoint.CommonBandMassBudget

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace YauGap.Geometry

open YauGap.Moving

/-- One positive horizon works for all of the common-scale bounds,
including the correction tail at the common upper time. -/
theorem exists_common_weight_short_time {U c C : ℝ} (hU : 0 < U) (hc : 0 < c) (hC : 0 < C) :
    ∃ T₀ > 0, ∀ T, 0 < T → T ≤ T₀ →
      T ≤ 1 ∧ 2*T ≤ U ∧ 4*cutoffTime T ≤ U ∧
      (1536*C)*Real.exp 1920000*(2^52:ℝ)*T^48 ≤ 1 ∧
      (2^57:ℝ)*Real.exp 1920000*T^30 ≤ 1 ∧
      (768*C)*(2^196:ℝ)*T^36 ≤ 1 ∧
      (10^9:ℝ)*9 ≤ -Real.log T ∧ Real.log (768*C) ≤ 3*(-Real.log T) ∧
      (2/3:ℝ)*(T^96/U^144) ≤ c/2 := by
  let ε := Real.sqrt (32*U)
  have hε : 0 < ε := Real.sqrt_pos.2 (by positivity)
  have hεU : ε^2/32 = U := by unfold ε; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨δ,hδ,hT⟩ := exists_single_weight_short_time hε hC
  have hTail : ContinuousAt (fun t : ℝ => (2/3:ℝ)*(t^96/U^144)) 0 :=
    continuousAt_const.mul ((continuous_id.pow 96).continuousAt.div_const _)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, (2/3:ℝ)*(t^96/U^144) < c/2 :=
    hTail.eventually_lt (g := fun _ => c/2) continuousAt_const (by simp; positivity)
  obtain ⟨η,hη,hηT⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min δ (η/2),lt_min hδ (half_pos hη),?_⟩
  intro T hT₀ hT₁
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hT T hT₀ (hT₁.trans (min_le_left _ _))
  have hD : dist T 0 < η := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hT₀]
    exact (hT₁.trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  have hL : Real.log (768*C) ≤ Real.log (1536*C) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [hεU] at h₂ h₃
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hL.trans h₈,(hηT hD).le⟩

end YauGap.Geometry
