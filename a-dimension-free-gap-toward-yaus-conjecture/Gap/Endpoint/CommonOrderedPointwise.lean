module

public import Gap.Endpoint.CommonOrderedObstacles
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Endpoint.BaseMarkerOverlap

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Recovery
open scoped ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}

/-- A common fourth-power weight is controlled by its actual signed
source. This includes the zero-source case before pruning the list. -/
theorem commonObstacle_weight_le_source (O : CommonObstacle hn p pair s) (hs : 0 ≤ s) :
    ∀ᵐ x ∂weighted ρ, O.weight x ≤ O.M^3*|weightedH2Value p O.q x| := by
  have hU := obstacle_solution_below hn p pair hs O.ε_pos.le O.obstacle_eq
  filter_upwards [hU,O.source_bound] with x hx hM
  let z := max (weightedH2Value p O.u x-O.b) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hzX : z ≤ |weightedH2Value p O.q x| := by
    apply max_le _ (abs_nonneg _)
    exact (sub_le_self _ O.b_nonneg).trans (hx.trans (le_abs_self _))
  have hzM : z ≤ O.M := hzX.trans hM
  change z^4 ≤ _
  have h₁ := pow_le_pow_left₀ hz hzM 3
  calc
    _ = z^3*z := by ring
    _ ≤ O.M^3*|weightedH2Value p O.q x| :=
      mul_le_mul h₁ hzX hz (pow_nonneg O.M_nonneg _)

theorem commonObstacle_weight_zero_when_source_zero (O : CommonObstacle hn p pair s)
    (hs : 0 ≤ s) (hq : weightedH2Value p O.q=0) :
    O.weight =ᵐ[weighted ρ] 0 := by
  filter_upwards [commonObstacle_weight_le_source O hs,Lp.coeFn_zero ℝ 2 (weighted ρ)]
    with x hx hzero
  have hi : weightedH2Value p O.q x=0 := by rw [hq]; exact hzero
  rw [hi,abs_zero,mul_zero] at hx
  exact le_antisymm hx (obstacleWeight_nonneg _ _ _)

/-- The actual paired tail has a dimension-independent pointwise
bound at each fixed approximation order, including both signs. -/
theorem ordered_obstacle_fourth_power (hs : 0 ≤ s) (L : Finset ℕ)
    (q : ℕ → RoundDomain n) (O : ℕ → Bool → CommonObstacle hn p pair s)
    {M : ℝ} (hM : 0 ≤ M)
    (hM' : ∀ l ∈ L, ∀ b, (O l b).M=M)
    (hQ : ∀ l ∈ L, (O l true).q=q l ∧ (O l false).q= -(q l))
    (hSum : ∀ᵐ x ∂weighted ρ, (∑ l ∈ L, |weightedH2Value p (q l) x|) ≤ M) :
    ∀ᵐ x ∂weighted ρ, (∑ l ∈ L, ((O l true).weight x+(O l false).weight x)) ≤ 2*M^4 := by
  have hu (l : ℕ) (hl : l ∈ L) : ∀ᵐ x ∂weighted ρ,
      (O l true).weight x+(O l false).weight x ≤ 2*M^3*|weightedH2Value p (q l) x| := by
    have hp := commonObstacle_weight_le_source (O l true) hs
    have hn := commonObstacle_weight_le_source (O l false) hs
    rw [hM' l hl true,(hQ l hl).1] at hp
    rw [hM' l hl false,(hQ l hl).2,map_neg] at hn
    filter_upwards [hp,hn,Lp.coeFn_neg (weightedH2Value p (q l))] with x hp hn he
    rw [he,Pi.neg_apply,abs_neg] at hn
    linarith only [hp,hn]
  filter_upwards [hSum,L.eventually_all.mpr hu] with x hx hB
  calc
    _ ≤ ∑ l ∈ L,2*M^3*|weightedH2Value p (q l) x| := Finset.sum_le_sum hB
    _ = 2*M^3*(∑ l ∈ L,|weightedH2Value p (q l) x|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)

/-- The fixed-order pointwise budget is paid by the original actual
amplitude family in Lemma 5.3 and its upper-tail truncation. -/
theorem actual_ordered_obstacle_fourth_power (hs : 0 < s) {j : ℕ} (hj : 0 < j)
    {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) (L : Finset ℕ)
    (O : ℕ → Bool → CommonObstacle hn p pair s)
    (hM : ∀ l ∈ L, ∀ b, (O l b).M=baseMaskPointwiseBound j)
    (hQ : ∀ l ∈ L,
      let q := actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)
      (O l true).q=q ∧ (O l false).q= -q) :
    ∀ᵐ x ∂round n, (∑ l ∈ L, ((O l true).weight x+(O l false).weight x)) ≤ 2*(baseMaskPointwiseBound j)^4 := by
  have h := ordered_obstacle_fourth_power hs.le L
    (fun l => actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l))
    O (baseMaskPointwiseBound_nonneg j) hM hQ
    (actual_base_response_sum_abs hn p pair hs hj ha L)
  exact (Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le h

end YauGap.Endpoint
