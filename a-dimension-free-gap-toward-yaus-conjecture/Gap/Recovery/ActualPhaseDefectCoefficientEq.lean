module
public import Gap.Recovery.ActualPhaseDefectExteriorTail
public import Gap.Recovery.ActualDefectProfiles

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j J k : ℕ} {K T α : ℝ}
  {c : ℕ→ℝ} {hc : ∀ j,0<c j}
  (P : RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

/-- The round coefficients and weighted original approximants agree in
the exact product. The compact local realization of ζ is equal to the
original ζ on its true nonnegative tail. -/
theorem phaseCoefficientValue_eq_original {ℓ : ℕ} (hℓ : 0<ℓ)
    (hZero : ∀ l≥P.O.N ℓ,P.O.up ℓ l=0 ∧ P.O.un ℓ l=0)
    {Φ ζ : ℝ→ℝ} (hΦ : Continuous Φ) (hζ : ContDiff ℝ 2 ζ) :
    phaseCoefficientValue P ℓ Φ (localTailCutoff ζ)=ᵐ[(round (I k).dim).prod (dyadicLogTime P.indices T)]
      fun z=>ζ (P.O.coefficientTail ℓ z.2.1 z.1)*Φ (P.O.coefficientValue ℓ z.2.1 z.1) := by
  let Q (z : PhaseProduct (I k).dim) := ζ (P.O.coefficientTail ℓ z.2.1 z.1)*Φ (P.O.coefficientValue ℓ z.2.1 z.1)
  have hQ : Measurable Q := phaseProduct_of_rows_measurable
    (fun i z=>ζ (P.O.coefficientTail ℓ i z.2)*Φ (P.O.coefficientValue ℓ i z.2))
      (fun i=>((hζ.continuous.measurable.comp (P.O.coefficientTail_measurable ℓ i)).comp measurable_snd).mul
        ((hΦ.measurable.comp (P.O.coefficientValue_measurable ℓ i)).comp measurable_snd))
  have hM := phaseCoefficientValue_measurable P ℓ hΦ (localTailCutoff_smooth hζ).continuous
  have hSet : MeasurableSet {z : PhaseProduct (I k).dim | phaseCoefficientValue P ℓ Φ (localTailCutoff ζ) z=Q z} :=
    measurableSet_eq_fun hM hQ
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  apply (Measure.ae_ae_comm hSet).mpr
  filter_upwards [] with t
  have hJ : ⇑(roundH2Value (P.O.signedDomain ℓ t.1))=ᵐ[round (I k).dim] P.O.coefficientValue ℓ t.1 := by
    rw [← P.O.signedDomain_value]
    have he : ⇑(weightedH2Value (p k) (P.O.signedDomain ℓ t.1))=ᵐ[round (I k).dim]
        ⇑(roundH2Value (P.O.signedDomain ℓ t.1)) :=
      (Measure.absolutelyContinuous_of_le_smul (p k).le_weighted).ae_le
        ((p k).volumeToWeighted_ae (roundH2Value (P.O.signedDomain ℓ t.1)))
    exact he.symm
  have hH : ⇑(roundH2Value (P.O.tailDomain ℓ t.1))=ᵐ[round (I k).dim] P.O.coefficientTail ℓ t.1 := by
    rw [← P.O.tailDomain_value]
    have he : ⇑(weightedH2Value (p k) (P.O.tailDomain ℓ t.1))=ᵐ[round (I k).dim]
        ⇑(roundH2Value (P.O.tailDomain ℓ t.1)) :=
      (Measure.absolutelyContinuous_of_le_smul (p k).le_weighted).ae_le
        ((p k).volumeToWeighted_ae (roundH2Value (P.O.tailDomain ℓ t.1)))
    exact he.symm
  have hH₀ := (P.O.coefficient_domain_bounds hℓ hZero t.1).2
  filter_upwards [hJ,hH,hH₀] with x hj hh hh₀
  change Φ (roundH2Value (P.O.signedDomain ℓ t.1) x)*localTailCutoff ζ (roundH2Value (P.O.tailDomain ℓ t.1) x)=Q (x,t)
  rw [localTailCutoff_eq hh₀.1.1,hj,hh]
  unfold Q
  ring

theorem phaseCoefficientValue_fullBump_eq_one {ℓ : ℕ} (hℓ : 0<ℓ)
    (hZero : ∀ l≥P.O.N ℓ,P.O.up ℓ l=0 ∧ P.O.un ℓ l=0) :
    let B := CommonOrderObstacleFamily.coefficientFixedBound ℓ
    let hB : 0<B := zero_lt_one.trans_le (CommonOrderObstacleFamily.coefficientFixedBound_pos ℓ)
    let b := fullBoundBump hB
    phaseCoefficientValue P ℓ b b=ᵐ[(round (I k).dim).prod (dyadicLogTime P.indices T)] (fun _=>1) := by
  intro B hB b
  have hM := phaseCoefficientValue_measurable P ℓ b.continuous b.continuous
  have hSet : MeasurableSet {z : PhaseProduct (I k).dim | phaseCoefficientValue P ℓ b b z=1} :=
    measurableSet_eq_fun hM measurable_const
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  apply (Measure.ae_ae_comm hSet).mpr
  filter_upwards [] with t
  obtain ⟨hJ,hH⟩ := P.O.coefficient_domain_bounds hℓ hZero t.1
  filter_upwards [hJ,hH] with x hj hh
  change b (roundH2Value (P.O.signedDomain ℓ t.1) x)*b (roundH2Value (P.O.tailDomain ℓ t.1) x)=1
  have hH₁ : |roundH2Value (P.O.tailDomain ℓ t.1) x|≤B := by rw [abs_of_nonneg hh.1.1];exact hh.1.2
  rw [fullBoundBump_one hB hj.1,fullBoundBump_one hB hH₁,one_mul]

end YauGap.Recovery
