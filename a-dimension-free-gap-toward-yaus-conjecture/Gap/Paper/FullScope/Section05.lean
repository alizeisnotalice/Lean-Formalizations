module
public import Gap.Paper.Mixed
public import Gap.Paper.Clipping
public import Gap.Paper.DyadicMaskFullScope

@[expose] public noncomputable section

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open YauGap.Selection YauGap.Mixed

/- Original numbered environment 5.1: common_mixed_derivative; actual original source declaration YauGap.Paper.proposition_5_1_common. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_5_1_common_mixed_derivative {I : ℕ → Input} {C : ℝ} (r : CommonTestResponses I C)
    (q : ∀ i, Form (I i).dim) (d : ∀ i, Two (I i).dim)
    (hd : ∀ i, Exterior (q i) (d i)) {K : ℝ}
    (hK : ∀ i, bound (I i).ρ (I i).A (r.s i) (q i) (d i) ≤ K) :
    Tendsto (fun i => mixedStressPair (weighted (I i).ρ) (I i).A (r.a i) (q i) -
      (r.s i/2) * mixedRoundPair (r.a i) (q i)) atTop (𝓝 0) := by
  first
  | exact YauGap.Paper.proposition_5_1_common
  | apply YauGap.Paper.proposition_5_1_common <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry YauGap.Selection YauGap.Endpoint YauGap.Moving

/- Original numbered environment 5.2: common_positive_majorant; actual original source declaration YauGap.Paper.lemma_5_2_common. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_5_2_common_positive_majorant {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B) :
    Clipping r := by
  first
  | exact YauGap.Paper.lemma_5_2_common
  | apply YauGap.Paper.lemma_5_2_common <;> assumption
end
end YauGap.Paper

namespace YauGap.Endpoint
section
open MeasureTheory Filter Set
open scoped ContDiff Topology
open YauGap.Geometry YauGap.Moving YauGap.Selection

/- Original numbered environment 5.3: all_dyadic_integer_masks; actual original source declaration YauGap.Endpoint.lemma_5_3_full_scope. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_5_3_all_dyadic_integer_masks :
    let χ := dyadicAmplitudeCutoff
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x, |x| ≤ 1 → χ x = 1) ∧ (∀ x, 2 < |x| → χ x = 0) ∧
      ∀ (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
        (p : ∀ i, RoundDensityBounds (I i).ρ) (j : ℕ) (hj : 2 ≤ j),
      let _ (i : ℕ) : IsProbabilityMeasure (weighted (I i).ρ) := (I i).pair.2.2.1.1
      let npos (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
      let z i l := amplitudeMaskGraph dyadicAmplitudeCutoff_smooth
        (fun _ hx ↦ dyadicAmplitudeCutoff_zero hx) (by omega : 0 < j) l (r.smooth i).2.1
      let P i := graphPhysicalP (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i)
      let y i l := actualAmplitudePredecessor (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let q i l := actualAmplitudeResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let xq i l := actualAmplitudeSecondResponse (npos i) (p i) (I i).pair.1.continuous (r.scale_pos i) (z i l) l
      let V i := weightedH2Value (p i)
      let X i := weightedH2X (p i) (I i).pair.1.continuous (r.s i)
      let N i := graphClipNorm (p i) (I i).pair (r.s i)
      let err i l := (N i (amplitudeScale l • q i l-z i l))^2
      let defc i l := (amplitudeScale l)^2*physicalGraphDefect (p i) (I i).pair (q i l) (q i l)
      (∀ i l, X i (y i l) = V i (q i l) ∧ V i (xq i l) = X i (q i l)) ∧
      (∀ i, Summable (err i) ∧ Summable (defc i)) ∧
      (limsup (fun i ↦ ∑' l, err i l) atTop + limsup (fun i ↦ ∑' l, defc i l) atTop ≤ C/j) ∧
      (∀ i, ∃ Q : ℤ → Amb (I i).dim → ℝ, ∃ hQ : ∀ l, ContDiff ℝ ∞ (Q l),
        (∀ l, smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (Q l) (hQ l) = q i l) ∧
        ∀ x, ‖x‖ = Real.sqrt (I i).dim →
          Summable (fun l ↦ |Q l x|) ∧ Summable (fun l ↦ |Xop (r.s i) (I i).ρ (Q l) x|) ∧
          (∑' l, |Q l x|) ≤ 16*(4*(j:ℝ)+1)*2^(2*(j:ℝ)) ∧
          (∑' l, |Xop (r.s i) (I i).ρ (Q l) x|) ≤ 32*(4*(j:ℝ)+1)*2^(2*(j:ℝ))) ∧
      ∀ᶠ i in atTop, (∀ S : Finset ℤ,
        (∑ l ∈ S, (amplitudeScale l)^2*amplitudePredecessorBudget (p i) (I i).pair (r.s i)
          (y i l) (q i l) (xq i l)) ≤ 1344*D*j) ∧
        (∀ (S : Finset ℤ) (T : Finset ℕ) (c : ℕ → ℝ),
          (∑ l ∈ S, (N i (∑ k ∈ T, c k • ((P i)^[k]) (z i l)))^2) ≤
            (∑ k ∈ T, |c k|)^2*D*j) := by
  first
  | exact YauGap.Endpoint.lemma_5_3_full_scope
  | apply YauGap.Endpoint.lemma_5_3_full_scope <;> assumption
end
end YauGap.Endpoint

