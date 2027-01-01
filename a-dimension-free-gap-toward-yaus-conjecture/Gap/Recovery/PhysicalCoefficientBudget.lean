module
public import Gap.Recovery.PhysicalCoefficientInputs
public import Gap.Recovery.ActualRecoveryM25GraphCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0<s} {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

set_option maxHeartbeats 1800000 in
theorem actual_recovery_negative_obstacle_form_budget
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j i : ℕ} (hj : 0 < j)
    (hi : i < O.N j) :
    let K := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j i
    (graphClipNorm p pair s (O.un j i))^2 ≤ 50*K := by
  intro K
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let ε := (coefficientOrderParameters L j).ε
  let y := -(commonOrderPredecessor (hn := hn) (p := p) (pair := pair) hs ha j i)
  let q := -(commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j i)
  let qX := -(commonOrderSecond (hn := hn) (p := p) (pair := pair) hs ha j i)
  let N := graphClipSeminorm hn p pair hs.le
  have hBudgetEq : amplitudePredecessorBudget p pair s y q qX=K := by
    unfold y q qX K commonOrderPhysicalCost
    exact amplitude_predecessor_budget_neg _ _ _
  have hK := baseMaskPredecessor_nonneg hn p pair hs.le y q qX
  have hQX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q := by
    unfold qX q commonOrderSecond commonOrderResponse
    simp only [map_neg,dite_eq_left hj,neg_inj]
    exact actualAmplitudeSecondResponse_value hn p pair.1.continuous hs
      (baseMaskGraph ha hj i) (retainedMaskLabel i)
  have hε : 0 < ε := (coefficientOrderParameters L j).ε_pos
  have hε₁ : ε≤1 := (coefficientOrderParameters L j).ε_le
  have hE (v : RoundDomain n) : 0 ≤ physicalGraphEnergy p pair v :=
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤2)).trans (weighted_graph_half hn pair p v)
  have hSpace : s*‖roundH2Gradient y‖^2 ≥ 0 := mul_nonneg hs.le (sq_nonneg _)
  obtain ⟨u,hu,_,_,hErr⟩ := exists_round_obstacle_defect_budget hn p pair hs hε hε₁ hK.1
    q qX hQX hK.2.1 hK.2.2.1 (by rw [← hQX]; exact hK.2.2.2)
  obtain ⟨u₀,_,hUniq⟩ := existsUnique_roundObstacle hn p pair hs hε
    (weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q)) q
  have hU : O.un j i = u :=
    (hUniq _ (O.equations j i hi).2).trans (hUniq u hu).symm
  have hGrad : s*‖roundH2Gradient q‖^2 ≤
      (‖weightedH2Value p q‖^2+‖weightedH2Value p qX‖^2)/2 := by
    change s*‖q.val.2.1‖^2 ≤ _
    rw [← weighted_value_X_eq hn p pair s q,← hQX]
    have h := real_inner_le_norm (weightedH2Value p q) (weightedH2Value p qX)
    nlinarith only [h,sq_nonneg (‖weightedH2Value p q‖-‖weightedH2Value p qX‖)]
  have hNormQ : (N q)^2 ≤ 2*K := by
    change (graphClipNorm p pair s q)^2 ≤ _
    rw [graphClipNorm_square hn p pair hs.le]
    rw [← hBudgetEq]
    unfold amplitudePredecessorBudget
    nlinarith only [hGrad,hE q,hE qX,hE y,hSpace,
      sq_nonneg ‖weightedH2Value p q‖,sq_nonneg ‖weightedH2Value p qX‖]
  have hB : graphDefectPair p pair.2.1.continuous q q ≤ (N q)^2 := by
    change _ ≤ (graphClipNorm p pair s q)^2
    rw [graphClipNorm_square hn p pair hs.le]
    unfold graphDefectPair physicalGraphEnergy
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [sq_nonneg ‖weightedH2Value p q‖,
      sq_nonneg ‖weightedCenteredValue p q‖,mul_nonneg hs.le (sq_nonneg ‖roundH2Gradient q‖)]
  have hErr' : (N (q-u))^2 ≤ (N q)^2+17*K := by
    change (graphClipNorm p pair s (q-u))^2 ≤ _
    rw [graphClipNorm_square hn p pair hs.le]
    have hS := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hε₁) hK.1
    rw [hBudgetEq] at hS
    rw [hBudgetEq] at hErr
    change Real.sqrt ε * K ≤ 1*K at hS
    change ‖weightedH2Value p (q-u)‖^2+s*‖roundH2Gradient (q-u)‖^2+
      physicalGraphEnergy p pair (q-u) ≤ graphDefectPair p pair.2.1.continuous q q + 17*Real.sqrt ε*K at hErr
    linarith only [hErr,hB,hS]
  have hTri : N u ≤ N q+N (q-u) := by
    simpa only [sub_sub_cancel] using map_sub_le_add N q (q-u)
  have hSq := pow_le_pow_left₀ (apply_nonneg N _) hTri 2
  rw [hU]
  change (N u)^2 ≤ _
  nlinarith only [hSq,hNormQ,hErr',sq_nonneg (N q-N (q-u))]


/-- The actual full finite masked obstacle pair has one uniform fixed-order
quadratic bound over every finite list, including true zeros above N. -/
theorem physical_coefficient_pair_budget
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j : ℕ} (hj : 0<j)
    (hZero : ∀ l≥O.N j,O.up j l=0 ∧ O.un j l=0)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff)
    (V : Finset ℕ) :
    ∑ l∈V,(amplitudeLevel l*(graphClipNorm p pair s (O.up j l)+graphClipNorm p pair s (O.un j l)))^2≤
      200*commonOrderCostBound L j := by
  let N := graphClipSeminorm hn p pair hs.le
  let K l := commonOrderPhysicalCost (hn:=hn) (p:=p) (pair:=pair) hs ha j l
  have hK := common_order_physical_cost_sum (hn:=hn) (p:=p) (pair:=pair) hs ha hNorm hL hj V
  calc
    _ ≤ ∑ l∈V,200*((amplitudeLevel l)^2*K l) := by
      apply Finset.sum_le_sum
      intro l hl
      change (amplitudeLevel l*(N (O.up j l)+N (O.un j l)))^2≤_
      by_cases h : l<O.N j
      · have hUp := actual_recovery_obstacle_form_budget O hj h
        have hUn := actual_recovery_negative_obstacle_form_budget O hj h
        change (N (O.up j l))^2≤50*K l at hUp
        change (N (O.un j l))^2≤50*K l at hUn
        have he : (N (O.up j l)+N (O.un j l))^2≤200*K l := by
          nlinarith only [hUp,hUn,sq_nonneg (N (O.up j l)-N (O.un j l))]
        rw [mul_pow]
        calc
          _ ≤ (amplitudeLevel l)^2*(200*K l) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
          _ = _ := by ring
      · rw [(hZero l (le_of_not_gt h)).1,(hZero l (le_of_not_gt h)).2,map_zero,add_zero,mul_zero]
        rw [zero_pow (by decide : 2≠0)]
        exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (common_order_physical_cost_nonneg (hn:=hn) (p:=p) (pair:=pair) hs ha j l))
    _ = 200*(∑ l∈V,(amplitudeLevel l)^2*K l) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by norm_num)

end YauGap.Recovery
