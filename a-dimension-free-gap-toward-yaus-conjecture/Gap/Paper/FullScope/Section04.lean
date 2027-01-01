module
public import Gap.Paper.Selection
public import Gap.Paper.Potential

@[expose] public noncomputable section

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open YauGap.Selection

/- Original numbered environment 4.1: common_scale_response_selection; actual original source declaration YauGap.Paper.lemma_4_1_common. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_4_1_common_scale_response_selection (u : ℕ → Input) (h : Tendsto (fun i => (u i).cost) atTop (𝓝 (1/2))) :
    Nonempty (CommonTestResponses u 648) := by
  first
  | exact YauGap.Paper.lemma_4_1_common
  | apply YauGap.Paper.lemma_4_1_common <;> assumption
end
end YauGap.Paper

namespace YauGap.Paper
section
open MeasureTheory Filter Set
open scoped Topology ContDiff
open YauGap.Selection YauGap.Moving YauGap.Geometry

/- Original numbered environment 4.2: common_vanishing_scale; actual original source declaration YauGap.Paper.proposition_4_2_common. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_4_2_common_vanishing_scale (I : ℕ → Input) {C : ℝ} (r : CommonTestResponses I C) :
    Tendsto r.s atTop (𝓝 0) ∧
    Tendsto (fun i => massSq (round (I i).dim) (fun x => Real.sqrt (r.s i)*r.a i x)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (r.a i x)^2 * min 1 (r.s i*(r.a i x)^2) ∂weighted (I i).ρ)
      atTop (𝓝 0) := by
  first
  | exact YauGap.Paper.proposition_4_2_common
  | apply YauGap.Paper.proposition_4_2_common <;> assumption
end
end YauGap.Paper

