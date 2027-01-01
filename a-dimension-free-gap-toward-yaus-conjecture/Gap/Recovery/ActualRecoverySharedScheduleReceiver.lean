module
public import Gap.Recovery.ActualRecoverySharedSchedule

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection
open scoped NNReal ENNReal ContDiff Topology

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}
  {a : Amb n→ℝ} {ha : ContDiff ℝ ∞ a} {hs : 0<s} {L : NNReal}

/-- Read the shared schedule on the actual retained totalized row
function. No dummy row contributes area or gradient cost. -/
theorem recovery_shared_schedule_row_bounds
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (J : ℕ) (I : Finset ℕ)
    (cJ : ℕ→ℝ) (hcJ : ∀ j,0<cJ j)
    (hq : ∀ i∈I,∃ z∈commonOrderIndices J i O.N,weightedH2Value p (O.source z).q≠0)
    (Q : ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
    (hQ : ∀ i (hi : i∈I),Q i=(O.physicalSources J i cJ hcJ (hq i hi)).pruneZero)
    {T c C : ℝ} (hc : c≤1/8) (hC : 16≤C)
    {B P : ℝ}
    (hGrad : let X (i : {i // i∈I}) := (O.physicalSources J i.1 cJ hcJ (hq i.1 i.2)).pruneZero
      (∑ i∈I.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
        (∫⁻ t,∫⁻ x in centralBand c C s (X i).scale t,
          ENNReal.ofReal (commonNormalizedScaleStressEnergy (X i) t x) ∂(X i).law ∂logTime T))≤ENNReal.ofReal B)
    (hVol : let X (i : {i // i∈I}) := (O.physicalSources J i.1 cJ hcJ (hq i.1 i.2)).pruneZero
      (∑ i∈I.attach,ENNReal.ofReal (amplitudeLevel i.1)^2*
        ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(X i).volumeBandBudget))≤ENNReal.ofReal P) :
    (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T))≤ENNReal.ofReal B ∧
    (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget))≤ENNReal.ofReal P := by
  dsimp only at hGrad hVol
  have hA : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      (∫⁻ t,∫⁻ x in centralBand c C s (Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T))≤ENNReal.ofReal B := by
    rw [← Finset.sum_attach]
    refine le_trans ?_ hGrad
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [hQ i.1 i.2]
  have hV : (∑ i∈I,ENNReal.ofReal (amplitudeLevel i)^2*
      ENNReal.ofReal (bandRoundVolumeConstant (1/8) 16*(Q i).volumeBandBudget))≤ENNReal.ofReal P := by
    rw [← Finset.sum_attach]
    refine le_trans ?_ hVol
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [hQ i.1 i.2]
  refine ⟨?_,hV⟩
  refine le_trans ?_ hA
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro t
  apply lintegral_mono_set
  intro x hx
  exact ⟨(mul_le_mul_of_nonneg_right hc hs.le).trans hx.1,hx.2.trans (mul_le_mul_of_nonneg_right hC hs.le)⟩

end YauGap.Recovery
