module

public import Gap.Endpoint.CommonRetainedActivationMass
public import Gap.Endpoint.ActualPhaseFamilyVolume

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- The particular positive base component, not merely some component of the
tail, survives zero pruning on every retained positive-mass marker row. -/
theorem CommonOrderObstacleFamily.retained_positive_component
    (O : CommonOrderObstacleFamily hn p pair hs ha L) {j J i : ℕ}
    (hj : j ∈ Finset.Icc 2 J) (hi : i < O.N j)
    (M : Lp ℝ 2 (weighted ρ)) (K : ℝ)
    (hPos : 0 < weighted ρ (O.retainedMarker j i M K))
    (c : ℕ → ℝ) (hc : ∀ j, 0 < c j)
    (hq : ∃ z ∈ commonOrderIndices J i O.N, weightedH2Value p (O.source z).q ≠ 0) :
    let X := (O.physicalSources J i c hc hq).pruneZero
    let z := (j,i,true)
    z ∈ X.indices ∧ (X.component z).b < 1/16 ∧
      c j*(1/4:ℝ)^4 ≤ X.c z*(5/16-(X.component z).b)^4 ∧
      (∀ t x, O.retainedContext j i M X t x 2 = weightedH2Value p (X.component z).u x) := by
  intro X z
  have hj₀ : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
  let Q := O.source z
  have hQ : weightedH2Value p Q.q ≠ 0 := by
    intro he
    have hB := obstacle_solution_below hn p pair hs.le Q.ε_pos.le Q.obstacle_eq
    have hqu : Q.u = O.up j i := (O.source_signed hj₀ hi).2.2.1
    rw [hqu,he] at hB
    have hU₀ : ∀ᵐ x ∂weighted ρ, weightedH2Value p (O.up j i) x ≤ 0 := by
      filter_upwards [hB,Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx hzero
      exact hx.trans (le_of_eq hzero)
    have hNull : weighted ρ (O.retainedMarker j i M K)=0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hU₀)
      exact not_le_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le hx.2.2.1)
    exact hPos.ne' hNull
  have hB : Q.b = (coefficientOrderParameters L j).θ := (O.source_shape z).2.1
  have hθ : (coefficientOrderParameters L j).θ < 1/16 := by
    apply (coefficientOrderParameters L j).θ_le.trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    have hj' : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    linarith only [hj']
  refine ⟨(CommonPhysicalSources.mem_pruneZero _ z).mpr
    ⟨mem_commonOrderIndices.mpr ⟨hj,Finset.mem_Ico.mpr ⟨le_rfl,hi⟩⟩,hQ⟩,hB.symm ▸ hθ,?_,?_⟩
  · change c j*(1/4:ℝ)^4 ≤ c j*(5/16-Q.b)^4
    rw [hB]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith only [hθ]) 4) (hc j).le
  · intro t x
    change weightedH2Value p (O.up j i) x = weightedH2Value p Q.u x
    rw [(O.source_signed hj₀ hi).2.2.1]

end YauGap.Endpoint
