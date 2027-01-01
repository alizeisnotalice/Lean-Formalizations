module

public import Gap.Endpoint.CommonPhysicalOrderForm
public import Gap.Endpoint.CommonPhysicalOrderSum
public import Gap.Endpoint.CommonSelectedOrders

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- Select the retained sets using the same base obstacle that is already
one of the common orders. Null sets in the marker list carry exactly zero
mass and are erased, so each selected tail has a nonzero source. -/
theorem CommonOrderObstacleFamily.retained_base_sets
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J : ℕ} (hj : j ∈ Finset.Icc 2 J)
    (R : Finset ℕ) (hN : ∀ i ∈ R, i < O.N j) (M : Lp ℝ 2 (weighted ρ)) {K₀ : ℝ}
    (hBase : HasBaseMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
      (coefficientOrderParameters L j).θ K₀ R ha M (j := j)
      (by have hJ := (Finset.mem_Icc.mp hj).1; exact zero_lt_two.trans_le hJ)) :
    let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
    let P := coefficientOrderParameters L j
    let F i := positiveObstacleMarker hn p pair hs P.ε_pos P.θ (O.up j i)
    let Y i := {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
      1/2 ≤ F i x ∧ 1/2 ≤ weightedH2Value p (O.up j i) x ∧ M x ≤ K₀*amplitudeLevel i}
    ∃ I : Finset ℕ, I ⊆ R ∧
      (∀ i ∈ I, MeasurableSet (Y i) ∧ 0 < weighted ρ (Y i)) ∧
      ((1/32 : ℝ≥0∞) ≤ ∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*(weighted ρ) (Y i)) ∧
      (∀ i ∈ I, ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0) := by
  classical
  intro _ P F Y
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hj₀ : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  let q i := commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j i
  obtain ⟨up,un,hM,hEq,hMass⟩ := hBase
  have hU (i : ℕ) (hi : i ∈ R) : up i=O.up j i := by
    obtain ⟨w,_,hUnique⟩ := existsUnique_roundObstacle hn p pair hs P.ε_pos
      (weightedH2Value p (intrinsicHeatAverageGraph hn p pair (P.ε^2) (q i))) (q i)
    have he := (hEq i hi).1
    apply (hUnique (up i) ?_).trans (hUnique (O.up j i) (O.equations j i (hN i hi)).1).symm
    simpa only [q,commonOrderResponse,dite_eq_left hj₀] using he
  have he (i : ℕ) (hi : i ∈ R) : Y i = {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
      1/2 ≤ positiveObstacleMarker hn p pair hs P.ε_pos P.θ (up i) x ∧
        1/2 ≤ weightedH2Value p (up i) x ∧ M x ≤ K₀*amplitudeLevel i} := by
    unfold Y F
    rw [hU i hi]
  let I := R.filter fun i => 0 < weighted ρ (Y i)
  have hSub : I ⊆ R := Finset.filter_subset _ _
  refine ⟨I,hSub,fun i hi => ⟨(he i (hSub hi)).symm ▸ hM i (hSub hi),(Finset.mem_filter.mp hi).2⟩,?_,?_⟩
  · apply hMass.trans_eq
    rw [show (∑ i ∈ I, ENNReal.ofReal (amplitudeLevel i)^2*(weighted ρ) (Y i)) =
        ∑ i ∈ R, ENNReal.ofReal (amplitudeLevel i)^2*(weighted ρ) (Y i) by
      unfold I
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hm : 0 < weighted ρ (Y i)
      · rw [ite_eq_left hm]
      · have hz : weighted ρ (Y i)=0 := le_antisymm (not_lt.mp hm) bot_le
        rw [ite_eq_right hm,hz,mul_zero]]
    exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
  · intro i hi
    exact O.base_nonzero hj (hN i (hSub hi)) (Finset.mem_filter.mp hi).2 (fun _ hx => hx.2.2.1)

/-- On each of the base marker sets the combined positive source
dominates a fixed positive constant depending only on the chosen order. -/
theorem CommonOrderObstacleFamily.retained_weight_lower
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J i : ℕ} (hj : j ∈ Finset.Icc 2 J)
    (hi : i < O.N j) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0) :
    ∀ᵐ x ∂weighted ρ, 1/2 ≤ weightedH2Value p (O.up j i) x →
      c j*(1/4:ℝ)^4 ≤ (O.physicalSources J i c hc hq).pruneZero.weight x := by
  let X := O.physicalSources J i c hc hq
  have hj₀ : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hI : (j,i,true) ∈ X.indices := mem_commonOrderIndices.mpr ⟨hj,Finset.mem_Ico.mpr ⟨le_rfl,hi⟩⟩
  have hShape := O.source_shape (j,i,true)
  have hU := (O.source_signed hj₀ hi).2.2.1
  have hθ : (coefficientOrderParameters L j).θ ≤ 1/4 :=
    (coefficientOrderParameters L j).θ_le.trans (by
      apply div_le_iff₀ (by positivity) |>.2
      have hJ : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      linarith only [hJ])
  filter_upwards [X.pruneZero_weight hs.le] with x hx hu
  change _ ≤ X.pruneZero.weight x
  rw [hx]
  apply X.weight_ge_component hI x (by norm_num)
  change (O.source (j,i,true)).b+1/4 ≤ weightedH2Value p (O.source (j,i,true)).u x
  rw [hShape.2.1,hU]
  linarith only [hθ,hu]

end YauGap.Endpoint
