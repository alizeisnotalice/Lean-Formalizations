module

public import Gap.Recovery.ActualRecoveryM25MovingCost
public import Gap.Recovery.ActualRecoveryRetainedJets
public import Gap.Endpoint.ActualMaskTailBudget
public import Gap.Recovery.ObservedVectorLp

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

/-- The actual graph norm controls the corresponding physical volume
gradient, in its original density-free round measure. -/
theorem recovery_graph_volume_cost (hn : 0<n) (hs : 0<s) (u : RoundDomain n) :
    (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient u x‖^2) ∂round n) ≤
      ENNReal.ofReal ((graphClipNorm p pair s u)^2) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hI := ((Lp.memLp (roundH2Gradient u)).integrable_norm_pow (p := 2) (by norm_num)).const_mul s
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => mul_nonneg hs.le (sq_nonneg _)),
    integral_const_mul,← hilbert_Lp_normSq,graphClipNorm_square hn p pair hs.le]
  have hE : 0 ≤ physicalGraphEnergy p pair u :=
    (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ)≤2)).trans (weighted_graph_half hn pair p u)
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hE))

/-- The same positive base marker used in the actual retained context
is the physical positive-threshold resolvent and its three-term form
norm contracts that of the literal common obstacle. -/
theorem actual_recovery_base_marker_norm_le
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ) :
    graphClipNorm p pair s (recoveryBaseMarkerDomain O j i) ≤
      graphClipNorm p pair s (O.up j i) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let ε := (coefficientOrderParameters L j).ε
  let θ := (coefficientOrderParameters L j).θ
  let G := Lp.posPart (weightedH2Value p (O.up j i) - Lp.const 2 (weighted ρ) (2*θ))
  let Z := obstacleZ p pair s (ε/2)
  let Zₑ := LinearEquiv.ofBijective Z.toLinearMap
    (bijective_obstacleZ hn p pair hs (half_pos (coefficientOrderParameters L j).ε_pos))
  let P := weightedGraphShift hn p pair.1.continuous
    (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)
  have he : recoveryBaseMarkerDomain O j i = P.symm G := by
    apply P.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change P (Zₑ.symm G) = G
    have hShift (u : RoundDomain n) : Z u = P u := by
      rw [weightedGraphShift_apply]
      change weightedH2Value p u + ((ε/2) • weightedH2X p pair.1.continuous s) u = _
      rw [weightedH2X_smul]
    rw [← hShift]
    change Zₑ (Zₑ.symm G) = G
    exact Zₑ.apply_symm_apply G
  rw [he]
  exact graphClipNorm_tail_positive_resolvent hn p pair hs.le
    (mul_pos (half_pos (coefficientOrderParameters L j).ε_pos) hs)
    (mul_nonneg (by norm_num) (coefficientOrderParameters L j).θ_pos.le) (O.up j i)

set_option maxHeartbeats 1400000 in
/-- A fixed original common order controls the actual positive obstacle's
whole round volume gradient, rather than assuming a separate field with
a bounded norm. -/
theorem actual_recovery_obstacle_form_budget
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j i : ℕ} (hj : 0 < j)
    (hi : i < O.N j) :
    let K := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j i
    (graphClipNorm p pair s (O.up j i))^2 ≤ 50*K := by
  intro K
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let ε := (coefficientOrderParameters L j).ε
  let y := commonOrderPredecessor (hn := hn) (p := p) (pair := pair) hs ha j i
  let q := commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j i
  let qX := commonOrderSecond (hn := hn) (p := p) (pair := pair) hs ha j i
  let N := graphClipSeminorm hn p pair hs.le
  have hK := baseMaskPredecessor_nonneg hn p pair hs.le y q qX
  have hQX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q := by
    unfold qX q commonOrderSecond commonOrderResponse
    simp only [dite_eq_left hj]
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
  have hU : O.up j i = u :=
    (hUniq _ (O.equations j i hi).1).trans (hUniq u hu).symm
  have hGrad : s*‖roundH2Gradient q‖^2 ≤
      (‖weightedH2Value p q‖^2+‖weightedH2Value p qX‖^2)/2 := by
    change s*‖q.val.2.1‖^2 ≤ _
    rw [← weighted_value_X_eq hn p pair s q,← hQX]
    have h := real_inner_le_norm (weightedH2Value p q) (weightedH2Value p qX)
    nlinarith only [h,sq_nonneg (‖weightedH2Value p q‖-‖weightedH2Value p qX‖)]
  have hNormQ : (N q)^2 ≤ 2*K := by
    change (graphClipNorm p pair s q)^2 ≤ _
    rw [graphClipNorm_square hn p pair hs.le]
    change _ ≤ 2*(amplitudePredecessorBudget p pair s y q qX)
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

/-- Uniform fixed-order sum of the two actual stationary marker volume
costs. The original response bound and actual finite list are retained. -/
theorem actual_recovery_base_volume_costs
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j : ℕ} (hj : 0<j)
    (I : Finset ℕ) (hI : ∀ i∈I, i<O.N j)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) :
    (∑ i∈I, ENNReal.ofReal (amplitudeLevel i)^2 *
      (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient (recoveryBaseMarkerDomain O j i) x‖^2) ∂round n)) ≤
        ENNReal.ofReal (50*commonOrderCostBound L j) ∧
    (∑ i∈I, ENNReal.ofReal (amplitudeLevel i)^2 *
      (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient (O.up j i) x‖^2) ∂round n)) ≤
        ENNReal.ofReal (50*commonOrderCostBound L j) := by
  let K i := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j i
  have hK := common_order_physical_cost_sum (hn := hn) (p := p) (pair := pair)
    hs ha hNorm hL hj I
  have hOne (i : ℕ) (hi : i∈I) (V : RoundDomain n)
      (hV : graphClipNorm p pair s V ≤ graphClipNorm p pair s (O.up j i)) :
      ENNReal.ofReal (amplitudeLevel i)^2 *
        (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient V x‖^2) ∂round n) ≤
      ENNReal.ofReal (50*((amplitudeLevel i)^2*K i)) := by
    rw [← ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
    have hVol : (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient V x‖^2) ∂round n) ≤
        ENNReal.ofReal (50*K i) := by
      refine (recovery_graph_volume_cost (p := p) (pair := pair) hn hs V).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hV 2).trans
        (actual_recovery_obstacle_form_budget O hj (hI i hi))
    refine (mul_le_mul' (le_rfl : ENNReal.ofReal ((amplitudeLevel i)^2) ≤ _) hVol).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hSum (V : ℕ → RoundDomain n)
      (hV : ∀ i∈I, graphClipNorm p pair s (V i) ≤ graphClipNorm p pair s (O.up j i)) :
      (∑ i∈I, ENNReal.ofReal (amplitudeLevel i)^2*
        (∫⁻ x, ENNReal.ofReal (s*‖roundH2Gradient (V i) x‖^2) ∂round n)) ≤
        ENNReal.ofReal (50*commonOrderCostBound L j) := by
    refine (Finset.sum_le_sum fun i hi => hOne i hi (V i) (hV i hi)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
        (common_order_physical_cost_nonneg (hn := hn) (p := p) (pair := pair) hs ha j i))),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK (by norm_num))
  exact ⟨hSum (recoveryBaseMarkerDomain O j) (fun i _ => actual_recovery_base_marker_norm_le O j i),
    hSum (O.up j) (fun _ _ => le_rfl)⟩

end YauGap.Recovery
