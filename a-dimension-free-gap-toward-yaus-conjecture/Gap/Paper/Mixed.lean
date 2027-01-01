module
public import Gap.Core.Mixed.Limit

/-! # Proposition 5.1 with the exterior derivative and varying dimensions -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace YauGap.Paper
open YauGap.Selection YauGap.Mixed

theorem proposition_5_1 {N : ℕ → ℕ} {I : EndpointSequence N} {C : ℝ}
    (r : EndpointResponses I C) (q : ∀ i, Form (N i)) (d : ∀ i, Two (N i))
    (hd : ∀ i, Exterior (q i) (d i)) {K : ℝ}
    (hK : ∀ i, Real.sqrt (intrinsic (I.ρ i) (I.A i) (q i)) +
      Real.sqrt (r.s i) * (‖q i‖ + dNorm (d i)) ≤ K) :
    Tendsto (fun i => mixedStressPair (weighted (I.ρ i)) (I.A i) (r.a i) (q i) -
      (r.s i/2) * mixedRoundPair (r.a i) (q i)) atTop (𝓝 0) :=
  common_limit (toCommon r) q d hd hK

theorem proposition_5_1_common {I : ℕ → Input} {C : ℝ} (r : CommonTestResponses I C)
    (q : ∀ i, Form (I i).dim) (d : ∀ i, Two (I i).dim)
    (hd : ∀ i, Exterior (q i) (d i)) {K : ℝ}
    (hK : ∀ i, bound (I i).ρ (I i).A (r.s i) (q i) (d i) ≤ K) :
    Tendsto (fun i => mixedStressPair (weighted (I i).ρ) (I i).A (r.a i) (q i) -
      (r.s i/2) * mixedRoundPair (r.a i) (q i)) atTop (𝓝 0) :=
  common_limit r q d hd hK

end YauGap.Paper
