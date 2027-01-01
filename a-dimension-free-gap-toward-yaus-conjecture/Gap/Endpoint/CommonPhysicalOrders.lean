module

public import Gap.Endpoint.CommonObstacleFormBudget
public import Gap.Endpoint.CommonPruneZero
public import Gap.Endpoint.CoefficientFamilyDiagonal

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal}

def commonOrderResponse (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (j l : ℕ) :
    RoundDomain n :=
  if hj : 0 < j then
    actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)
  else 0

def commonOrderPredecessor (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (j l : ℕ) :
    RoundDomain n :=
  if hj : 0 < j then
    actualAmplitudePredecessor hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)
  else 0

def commonOrderSecond (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (j l : ℕ) :
    RoundDomain n :=
  if hj : 0 < j then
    actualAmplitudeSecondResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)
  else 0

def commonOrderPhysicalCost (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (j l : ℕ) : ℝ :=
  amplitudePredecessorBudget p pair s (commonOrderPredecessor (hn := hn) (p := p) (pair := pair) hs ha j l)
    (commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l) (commonOrderSecond (hn := hn) (p := p) (pair := pair) hs ha j l)

def commonOrderCostBound (L : NNReal) (j : ℕ) : ℝ :=
  (1344*(2*(4*(j:ℝ)+1+5*(L:ℝ)^2/(j*(Real.log 2)^2))))*4

theorem commonOrderCostBound_pos (L : NNReal) (j : ℕ) : 0 < commonOrderCostBound L j := by
  unfold commonOrderCostBound
  have hJ : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ 5*(L:ℝ)^2/(j*(Real.log 2)^2) := by positivity
  linarith only [hJ,hq]

theorem common_order_physical_cost_nonneg (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (j l : ℕ) :
    0 ≤ commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l :=
  (baseMaskPredecessor_nonneg hn p pair hs.le _ _ _).1

theorem common_order_physical_cost_sum (hs : 0 < s) (ha : ContDiff ℝ ∞ a)
    (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2 ≤ 4)
    (hL : LipschitzWith L dyadicAmplitudeCutoff) {j : ℕ} (hj : 0 < j) (V : Finset ℕ) :
    (∑ l ∈ V,(amplitudeLevel l)^2*commonOrderPhysicalCost (hn := hn) (p := p) (pair := pair) hs ha j l) ≤
      commonOrderCostBound L j := by
  unfold commonOrderPhysicalCost commonOrderResponse commonOrderPredecessor commonOrderSecond
  simp only [dite_eq_left hj]
  exact (baseMask_actual_weighted_budget hn p pair hs hj hL ha V).trans
    (mul_le_mul_of_nonneg_left hNorm (by positivity))

/-- The actual two solved obstacle graphs of each order and amplitude
label. All parameters are the common coefficient-order parameters. -/
structure CommonOrderObstacleFamily (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (L : NNReal) where
  N : ℕ → ℕ
  up : ℕ → ℕ → RoundDomain n
  un : ℕ → ℕ → RoundDomain n
  equations : ∀ j l, l < N j → PairedObstacleEquations hn p pair s
    (coefficientOrderParameters L j).ε
    (commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l) (up j l) (un j l)

theorem zero_obstacle_equations {ε : ℝ} :
    PairedObstacleEquations hn p pair s ε 0 0 0 := by
  have hV : weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) 0)=0 := by
    simp [value_intrinsicHeatAverageGraph,obstacleForcing]
  unfold PairedObstacleEquations
  dsimp only
  simp only [neg_zero,map_zero,hV,sub_self,max_self,and_self]
  exact Eventually.of_forall fun _ => trivial

/-- The signed source for the common sum. Entries outside the finite
truncation have the genuine zero solution. -/
def CommonOrderObstacleFamily.source {hs : 0 < s} {ha : ContDiff ℝ ∞ a}
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (z : ℕ × (ℕ × Bool)) :
    CommonObstacle hn p pair s :=
  let j := z.1
  let l := z.2.1
  let P := coefficientOrderParameters L j
  if h : 0 < j ∧ l < O.N j then
    signedCommonObstacle hn p pair P.ε_pos P.θ_pos.le (baseMaskPointwiseBound_nonneg j)
      (commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l) (O.up j l) (O.un j l)
      (by
        rw [commonOrderResponse,dite_eq_left h.1]
        have hSum := actual_base_response_sum_abs hn p pair hs h.1 ha {l}
        simpa only [Finset.sum_singleton] using hSum)
      (O.equations j l h.2) z.2.2
  else
    ⟨P.ε,P.θ,baseMaskPointwiseBound j,P.ε_pos,P.θ_pos.le,baseMaskPointwiseBound_nonneg j,0,0,
      by
        rw [map_zero]
        exact (Lp.coeFn_zero ℝ 2 (weighted ρ)).mono fun _ hx => by
          have hz : (0 : Lp ℝ 2 (weighted ρ)) _=0 := hx
          rw [hz,abs_zero]
          exact baseMaskPointwiseBound_nonneg j,
      (zero_obstacle_equations (hn := hn) (p := p) (pair := pair) (s := s)).1⟩

theorem CommonOrderObstacleFamily.source_shape {hs : 0 < s} {ha : ContDiff ℝ ∞ a}
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (z : ℕ × (ℕ × Bool)) :
    (O.source z).ε=(coefficientOrderParameters L z.1).ε ∧
      (O.source z).b=(coefficientOrderParameters L z.1).θ ∧
      (O.source z).M=baseMaskPointwiseBound z.1 := by
  obtain ⟨j,l,b⟩ := z
  unfold CommonOrderObstacleFamily.source
  dsimp only
  split
  · cases b <;> exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

theorem CommonOrderObstacleFamily.source_signed {hs : 0 < s} {ha : ContDiff ℝ ∞ a}
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j l : ℕ} (hj : 0 < j) (hl : l < O.N j) :
    (O.source (j,l,true)).q=commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l ∧
      (O.source (j,l,false)).q= -(commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l) ∧
      (O.source (j,l,true)).u=O.up j l ∧ (O.source (j,l,false)).u=O.un j l := by
  unfold CommonOrderObstacleFamily.source
  dsimp only
  simp only [dite_eq_left (And.intro hj hl)]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem CommonOrderObstacleFamily.source_X_bound {hs : 0 < s} {ha : ContDiff ℝ ∞ a}
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j l : ℕ} (hj : 0 < j) (hl : l < O.N j)
    (b : Bool) :
    ∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s (O.source (j,l,b)).q x| ≤
      (O.source (j,l,b)).M := by
  rw [(O.source_shape (j,l,b)).2.2]
  have hBase := baseMask_actual_pointwise hn p pair hs hj ha {l} l (Finset.mem_singleton_self _)
  have hEq := O.source_signed hj hl
  cases b
  · rw [hEq.2.1,map_neg,commonOrderResponse,dite_eq_left hj]
    filter_upwards [hBase,Lp.coeFn_neg
      (weightedH2X p pair.1.continuous s
        (actualAmplitudeResponse hn p pair.1.continuous hs (baseMaskGraph ha hj l) (retainedMaskLabel l)))]
      with x hx hy
    rwa [hy,Pi.neg_apply,abs_neg]
  · rw [hEq.1,commonOrderResponse,dite_eq_left hj]
    exact hBase

end YauGap.Endpoint
