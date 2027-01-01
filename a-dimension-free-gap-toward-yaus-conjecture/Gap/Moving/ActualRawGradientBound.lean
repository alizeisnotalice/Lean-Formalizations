module

public import Gap.Moving.StressHeatPointBounds
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff

namespace YauGap.Moving

/-- Fixed-input bounds for the actual raw gradient and separately for
its auxiliary part, uniform down to zero heat time. These bounds are
used only to justify improper integrals. -/
theorem actual_raw_gradient_bound {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {l : ℝ} (hl : 0 < l) (hlU : l ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let U := ε^2/32
    let τ := weighted ρ
    let C := auxiliaryCorrectionCoeff ε
    let R := auxiliaryQuartic C l p (intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l)
    ‖gradS (actualMovingDensity hn p pair hε b u q l) x‖ ≤
      ((1+C*U^4)*M^4*p.upper)/Real.sqrt l ∧
      ‖gradS (stressHeatApply τ R l) x‖ ≤ (C*l^4*M^4*p.upper)/Real.sqrt l := by
  let τ := weighted ρ
  let U := ε^2/32
  let C := auxiliaryCorrectionCoeff ε
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l
  let R := auxiliaryQuartic C l p G
  let W := obstacleWeight b (weightedH2Value p u)
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hM₀ : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hq' : ∀ᵐ y ∂τ, (|weightedH2Value p q| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y he hy
    exact he.trans_le hy
  have hM₁ := intrinsicAuxiliaryGraph_le_const hn p pair (pow_pos hε 2) l M hq'
  have hWi := obstacleWeight_integrable p pair u b M hM₀
  have hRi : Integrable R τ := (obstacleWeight_integrable p pair G 0 M hM₁).const_mul _
  have hR₀ : 0 ≤ᵐ[τ] R := ae_of_all _ fun y => mul_nonneg (mul_nonneg hC (pow_nonneg hl.le _))
    (obstacleWeight_nonneg _ _ _)
  have hR₁ : ∀ᵐ y ∂τ, R y ≤ C*l^4*M^4 := by
    filter_upwards [hM₁] with y hy
    change C*l^4*(max (weightedH2Value p G y-0) 0)^4 ≤ _
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le hy hM) _)
      (mul_nonneg hC (pow_nonneg hl.le _))
  have hAux := (stressHeatApply_bounded_positive hn p pair hRi (by positivity) hR₀ hR₁ hl hx).2.2
  refine ⟨?_,hAux⟩
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (obstacleWeight_nonneg _ _)
  have hWR₀ : 0 ≤ᵐ[τ] W+R := by
    filter_upwards [hW₀,hR₀] with y hwy hry
    exact add_nonneg hwy hry
  have hWR₁ : ∀ᵐ y ∂τ, (W+R) y ≤ (1+C*U^4)*M^4 := by
    filter_upwards [hM₀,hR₁] with y hm hr
    have hw : W y ≤ M^4 := by
      change (max (weightedH2Value p u y-b) 0)^4 ≤ M^4
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le ((sub_le_self _ hb).trans hm) hM) 4
    have hR : C*l^4*M^4 ≤ C*U^4*M^4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlU 4) hC) (pow_nonneg hM _)
    exact (add_le_add hw (hr.trans hR)).trans_eq (by ring)
  exact (stressHeatApply_bounded_positive hn p pair (hWi.add hRi) (by positivity)
    hWR₀ hWR₁ hl hx).2.2

end YauGap.Moving
