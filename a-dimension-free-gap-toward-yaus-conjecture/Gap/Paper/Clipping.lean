module
public import Gap.Paper.Mixed
public import Gap.Angular.SelectedMajorant

/-! # Lemma 5.2 for the same responses as in the mixed estimate -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Selection YauGap.Endpoint YauGap.Moving

def Clipping {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B) : Prop :=
  ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
  ∃ p : ∀ i, RoundDensityBounds (I i).ρ, ∀ᶠ i in atTop,
    (∀ (H : Amb (I i).dim → ℝ) (dH : Amb (I i).dim → Amb (I i).dim),
      VolumeHOne H dH →
      clipRegionBudget (I i).dim (I i).ρ (I i).A (r.s i) (r.a i) H ≤
        D * sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH +
          ε i * (1 + sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH)) ∧
     (let hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
      let h := (I i).pair
      let a := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.a i) (r.smooth i).2.1
      let b := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.b i) (r.smooth i).2.2.1
      let c := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.c₂ i) (r.smooth i).2.2.2
      let M := actualAmplitudeMajorant hn (p i) h (r.scale_pos i) a b c
      let V := weightedH2Value (p i)
      let X := weightedH2X (p i) h.1.continuous (r.s i)
      graphClipNorm (p i) h (r.s i) M ≤ C ∧
      (∀ᵐ x ∂weighted (I i).ρ, |r.a i x| + |r.b i x| ≤ V M x) ∧
      (∀ᵐ x ∂weighted (I i).ρ, -(V M x) ≤ X M x))

theorem lemma_5_2_common {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B) :
    Clipping r := by
  let p (i) := Classical.choice (exists_roundDensityBounds (I i).pair.1.continuous
      (fun x hx => ((I i).pair.2.2.2 x hx).1))
  obtain ⟨C,hC,h1⟩ := selected_clipping_majorant I r p
  obtain ⟨M,hM,ε,hε,h2⟩ := selected_clipping_energy I r
  refine ⟨5*M,C,by positivity,hC,ε,hε,p,?_⟩
  filter_upwards [h1,h2] with i hi hj
  refine ⟨hj,hi.1,?_,hi.2.2⟩
  filter_upwards [hi.2.1,weightedH2Value_smooth_ae (p i) (r.smooth i).2.1,
    weightedH2Value_smooth_ae (p i) (r.smooth i).2.2.1] with x hx ha hb
  rwa [← ha,← hb]

theorem lemma_5_2 {N : ℕ → ℕ} {I : EndpointSequence N} {B : ℝ} (r : EndpointResponses I B) :
    Clipping (Mixed.toCommon r) := lemma_5_2_common _

end YauGap.Paper
