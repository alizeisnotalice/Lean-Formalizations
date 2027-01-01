module

public import Gap.Angular.SingleMellinBandBudget
public import Gap.Geometry.HalfGraphTools
public import Gap.Moving.ObstacleLinkedBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Endpoint

/-- The actual W16 initial source budgets have the required common
factor (sK), including the weak corrected Hessian. -/
theorem actual_W16_initial_energy_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M K T : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hT : T ≤ 1) (u q y : RoundDomain n) (qB : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x| ≤ M)
    (hEq : weightedH2Value p q = weightedH2X p h.1.continuous s y)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ x,⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    (hK : ⟪weightedH2Value p y,weightedH2L p A h.2.1.continuous y⟫_ℝ +
      ⟪weightedH2Value p q,weightedH2L p A h.2.1.continuous q⟫_ℝ ≤ K)
    (hy : s*‖roundH2Gradient y‖^2 ≤ K)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y-obstacleZ p h s ε q y) = 0) :
    singleMellinEnergy p h s T b M u q y ≤ (2+144*M^2+b⁻¹^2*M^4)*s*K := by
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let X := weightedH2X p h.1.continuous s
  let Y := roundH2Gradient y
  let Z := roundGraphCorrectedTensor A h.2.1.continuous s y
  let N := roundGraphNormalDefect A h.2.1.continuous s y
  let τ := weighted ρ
  have hPos := (weighted_value_pair_nonneg hn p h hs.le (y-q)).1
  change 0 ≤ ⟪V (y-q),L (y-q)⟫_ℝ at hPos
  rw [map_sub,map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at hPos
  have hSym : ⟪L y,V q⟫_ℝ = ⟪L q,V y⟫_ℝ := weighted_graph_L_symm hn h p y q
  have hCross₁ : ⟪V y,L q⟫_ℝ = ⟪L y,V q⟫_ℝ :=
    (real_inner_comm (L q) (V y)).trans hSym.symm
  have hCross₂ : ⟪V q,L y⟫_ℝ = ⟪L y,V q⟫_ℝ := real_inner_comm (L y) (V q)
  change ⟪V y,L y⟫_ℝ+⟪V q,L q⟫_ℝ ≤ K at hK
  have hCross : 2*⟪L y,V q⟫_ℝ ≤ K := by linarith only [hPos,hK,hCross₁,hCross₂]
  have hId := round_graph_corrected_identity hn p h hs y
  change ‖Z‖^2+‖N‖^2 = 2*s*(⟪L y,X y⟫_ℝ-⟪V y,X y⟫_ℝ/2) at hId
  have hEq' : V q = X y := hEq
  have hW := (weighted_value_pair_nonneg hn p h hs.le y).2
  change 0 ≤ ⟪V y,X y⟫_ℝ at hW
  have hZ : ‖Z‖^2 ≤ s*K := by
    rw [hEq'] at hCross
    nlinarith only [hId,sq_nonneg ‖N‖,mul_nonneg hs.le hW,
      mul_le_mul_of_nonneg_left hCross hs.le]
  have hY : s^2*T*‖Y‖^2 ≤ s*K := by
    have hp : 0 ≤ s^2*‖Y‖^2 := by positivity
    calc
      _ = T*(s^2*‖Y‖^2) := by ring
      _ ≤ s^2*‖Y‖^2 := mul_le_of_le_one_left hp hT
      _ = s*(s*‖Y‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hs.le
  have hE₁ := (actual_obstacle_mass_budget hn p h hs hε hb hM u q qB hqK hu hE).2.2.1
  have hE₂ : (∫ x,⟪A x (roundH2Gradient q x),roundH2Gradient q x⟫_ℝ ∂τ) ≤ K := by
    rw [← graph_stress_energy_identity hn p h q,real_inner_comm (V q) (L q)]
    have hy₀ := (weighted_value_pair_nonneg hn p h hs.le y).1
    change 0 ≤ ⟪V y,L y⟫_ℝ at hy₀
    linarith only [hy₀,hK]
  let B := b⁻¹^2*M^4
  have hC : 0 ≤ B := mul_nonneg (sq_nonneg _) (pow_nonneg hM _)
  have hui : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,qB] with x hx hq
    exact hx.trans ((le_abs_self _).trans hq)
  have hC₁ := obstacleRelativeEnergy_integrable p h u b M hui
  have hC₂ := (roundGraph_stressEnergy_integrable p h q).const_mul B
  have hh :
      (∫ x,singleCurlEnergy p A b M u q x ∂τ) ≤ 144*M^2*K+B*K := by
    unfold singleCurlEnergy
    rw [integral_add hC₁ hC₂,integral_const_mul]
    exact add_le_add hE₁ (mul_le_mul_of_nonneg_left hE₂ hC)
  change ‖Z‖^2+s^2*T*‖Y‖^2+s*(∫ x,singleCurlEnergy p A b M u q x ∂τ) ≤ _
  exact (add_le_add (add_le_add hZ hY) (mul_le_mul_of_nonneg_left hh hs.le)).trans_eq (by unfold B; ring)

end YauGap.Moving
