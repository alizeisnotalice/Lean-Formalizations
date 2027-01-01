module

public import Gap.Endpoint.CommonPhysicalOrders
public import Gap.Endpoint.ActualActivationSupport

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- The signed predecessor for the actual response at this order. -/
def commonOrderSignedPredecessor (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (z : ℕ × (ℕ × Bool)) :
    RoundDomain n :=
  let y := commonOrderPredecessor (hn := hn) (p := p) (pair := pair) hs ha z.1 z.2.1
  if z.2.2 then y else -y

theorem CommonOrderObstacleFamily.source_form
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j l : ℕ} (hj : 0 < j) (hl : l < O.N j)
    (b : Bool) :
    let Q := O.source (j,l,b)
    let y := commonOrderSignedPredecessor hn p pair hs ha (j,l,b)
    let K := commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l
    weightedH2Value p Q.q = weightedH2X p pair.1.continuous s y ∧
      ‖weightedH2Value p Q.q‖^2 ≤ K ∧
      (∫ x,⟪A x (roundH2Gradient Q.u x),roundH2Gradient Q.u x⟫_ℝ ∂weighted ρ) ≤ 9*K ∧
      ⟪weightedH2Value p y,weightedH2L p A pair.2.1.continuous y⟫_ℝ +
        ⟪weightedH2Value p Q.q,weightedH2L p A pair.2.1.continuous Q.q⟫_ℝ ≤ K ∧
      s*‖roundH2Gradient y‖^2 ≤ K := by
  intro Q y K
  let hY := commonOrderPredecessor (hn := hn) (p := p) (pair := pair) hs ha j l
  let q := commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l
  let qX := commonOrderSecond (hn := hn) (p := p) (pair := pair) hs ha j l
  have hV : weightedH2Value p q = weightedH2X p pair.1.continuous s hY := by
    unfold q hY commonOrderResponse commonOrderPredecessor
    simp only [dite_eq_left hj]
    exact (actualAmplitudeResponse_eq_X_predecessor hn p pair.1.continuous hs (baseMaskGraph ha hj l)
      (retainedMaskLabel l)).symm
  have hX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q := by
    unfold q qX commonOrderResponse commonOrderSecond
    simp only [dite_eq_left hj]
    exact actualAmplitudeSecondResponse_value hn p pair.1.continuous hs (baseMaskGraph ha hj l)
      (retainedMaskLabel l)
  have hShape : Q.ε ≤ 1 := by
    rw [(O.source_shape (j,l,b)).1]
    exact (coefficientOrderParameters L j).ε_le
  have hEqu := O.source_signed hj hl
  have hK : K=amplitudePredecessorBudget p pair s hY q qX := rfl
  cases b
  · have hQ : Q.q= -q := hEqu.2.1
    have hY' : y= -hY := rfl
    rw [hY',hQ,map_neg,map_neg,hV]
    refine ⟨rfl,?_⟩
    have hBudget : amplitudePredecessorBudget p pair s (-hY) Q.q (-qX) ≤ K := by
      rw [hQ,amplitude_predecessor_budget_neg,hK]
    have hX' : weightedH2Value p (-qX) = weightedH2X p pair.1.continuous s Q.q := by
      rw [hQ,map_neg,map_neg,hX]
    -- The form inequality keeps the actual obstacle graph.
    have h := (common_obstacle_W1_form_bounds hs Q hShape (-hY) (-qX) hX' hBudget).2
    rw [hQ] at h
    simpa only [map_neg,hV] using h
  · have hQ : Q.q=q := hEqu.1
    have hY' : y=hY := rfl
    have hBudget : amplitudePredecessorBudget p pair s hY Q.q qX ≤ K := by rw [hQ,hK]
    have hX' : weightedH2Value p qX = weightedH2X p pair.1.continuous s Q.q := by rw [hQ,hX]
    have h := (common_obstacle_W1_form_bounds hs Q hShape hY qX hX' hBudget).2
    exact ⟨by rw [hY',hQ,hV],hY'.symm ▸ h⟩

/-- Any retained positive-mass base marker is supplied by a nonzero
source in the actual common tail. -/
theorem CommonOrderObstacleFamily.base_nonzero
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J i : ℕ}
    (hj : j ∈ Finset.Icc 2 J) (hi : i < O.N j)
    {Y : Set (Amb n)} (hY : 0 < weighted ρ Y)
    (hU : ∀ x ∈ Y, 1/2 ≤ weightedH2Value p (O.up j i) x) :
    ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0 := by
  have hj₀ : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  let Q := O.source (j,i,true)
  refine ⟨(j,i,true),mem_commonOrderIndices.mpr ⟨hj,Finset.mem_Ico.mpr ⟨le_rfl,hi⟩⟩,?_⟩
  intro hq
  have hB := obstacle_solution_below hn p pair hs.le Q.ε_pos.le Q.obstacle_eq
  have hU₀ : ∀ᵐ x ∂weighted ρ, weightedH2Value p (O.up j i) x ≤ 0 := by
    have hqu : Q.u = O.up j i := (O.source_signed hj₀ hi).2.2.1
    rw [hqu,hq] at hB
    filter_upwards [hB,Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx h0
    exact hx.trans (le_of_eq h0)
  have hNull : weighted ρ Y=0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hU₀)
    exact not_le_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (hU x hx))
  exact hY.ne' hNull

end YauGap.Endpoint
