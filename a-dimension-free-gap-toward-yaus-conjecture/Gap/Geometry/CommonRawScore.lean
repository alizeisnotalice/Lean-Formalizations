module

public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Moving.ActualNormalScoreBudget

/-! # The physical common source carries the normal-score energy before averaging -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem common_component_raw_physical_score (O : CommonObstacle hn p pair s) (hs : 0 ≤ s)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ O.ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let C := commonAuxiliaryCorrectionCoeff O.ε
    let G := O.auxiliary l
    let R := auxiliaryQuartic C l p G
    let N := fun y => normalHeatScore A l x y*(O.weight y+R y)
    Integrable N (weighted ρ) ∧ 0 ≤ᵐ[weighted ρ] N ∧
      (∫ y,N y ∂weighted ρ) ≤ deriv (fun r => O.density r x) l+(201/400)*(O.density l x)/l := by
  intro C G R N
  let τ := weighted ρ
  let θ := O.ε^2
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hθ : 0 < θ := pow_pos O.ε_pos _
  have hθl : 0 < θ-2*l := by unfold θ at *; linarith only [hl,hlU]
  let q := |weightedH2Value p O.q|
  have hqM : ∀ᵐ y ∂τ, q y ≤ O.M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p O.q),O.source_bound] with y hy hqy
    exact hy.trans_le hqy
  have hG : ∀ᵐ y ∂τ, weightedH2Value p G y ≤ O.M :=
    intrinsicAuxiliaryGraph_le_const hn p pair hθ l O.M hqM
  have hOM : ∀ᵐ y ∂τ, weightedH2Value p O.u y ≤ O.M := by
    filter_upwards [obstacle_solution_below hn p pair hs O.ε_pos.le O.obstacle_eq,O.source_bound] with y hy hqy
    exact hy.trans ((le_abs_self _).trans hqy)
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
  have hWi : Integrable O.weight τ := obstacleWeight_integrable p pair O.u O.b O.M hOM
  have hRi : Integrable R τ := (obstacleWeight_integrable p pair G 0 O.M hG).const_mul (C*l^4)
  have hWp : 0 ≤ᵐ[τ] O.weight := ae_of_all _ fun y => obstacleWeight_nonneg _ _ y
  have hRp : 0 ≤ᵐ[τ] R := ae_of_all _ fun y =>
    mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) (obstacleWeight_nonneg _ _ y)
  have hPos : 0 ≤ᵐ[τ] N := by
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1,hWp,hRp] with y hy hAy hWy hRy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn hl hx hy).le)
      (add_nonneg hWy hRy)
  have hInt : Integrable N τ :=
    normalHeatScore_integrable_mul hn pair hl hx (hWi.add hRi)
  have hEw := obstacleRelativeEnergy_nonneg p pair O.u O.b
  have hEr : 0 ≤ᵐ[τ] auxiliaryQuartic_E C l p A G :=
    (obstacleRelativeEnergy_nonneg p pair G 0).mono fun y hy =>
      mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _)) hy
  have hRt : 0 ≤ᵐ[τ] auxiliaryQuartic_dot C l p pair G := by
    filter_upwards [auxiliaryQuartic_dot_lower hn p pair hθ (abs_nonneg _) hC hl,hRp] with y hy hRy
    have he : 0 ≤ 4/l-8/θ := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hθ hl]
      linarith only [hθl]
    exact (mul_nonneg he hRy).trans hy
  have hE : 0 ≤ stressHeatApply τ
      (obstacleRelativeEnergy O.b p A O.u+auxiliaryQuartic_E C l p A G+auxiliaryQuartic_dot C l p pair G) l x := by
    apply stressHeatApply_nonneg hn hl hx pair.2.2.1.2.1
    filter_upwards [hEw,hEr,hRt] with y hew her hrt
    exact add_nonneg (add_nonneg hew her) hrt
  have hScore := (common_component_moving_normal_score hn p pair hs O.ε_pos O.b_nonneg O.M_nonneg
    O.u O.q O.source_bound O.obstacle_eq hl hlU hx).2
  exact ⟨hInt,hPos,(le_add_of_nonneg_right (mul_nonneg (by norm_num) hE)).trans hScore⟩

end YauGap.Geometry
