module
public import Gap.Endpoint.CommonSignedDiagonal
public import Gap.Endpoint.CommonSelectedCoefficientExact
public import Gap.Recovery.ActualRecoveryList

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 2200000 in
/-- Select exactly the physical retained rows on one late signed input.
The same obstacle family carries every full coefficient budget and all
original positive-mass base markers. -/
theorem selected_recovery_physical_row
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ)
    (Nmin : ℕ→ℕ) (L : NNReal) {j J k : ℕ} (hj : 2≤j) (hjJ : j≤J)
    {K T α : ℝ} (hK : 0<K) (hT : 0<T) (hTs : T≤1/4) (hα : 0≤α)
    (hBase : HasCommonBaseRow I r p L (zero_lt_two.trans_le hj) K k)
    (hOrd : ∀ j∈Finset.Icc 2 J,HasCoefficientOrder I r p Nmin L j k)
    (hTop : ∀ᵐ x ∂weighted (I k).ρ,|r.a k x|<amplitudeLevel (Nmin k))
    (R₀ : Finset ℕ) (hR₀ : ∀ i∈R₀,r.s k*(amplitudeLevel i)^2≤α)
    (hRmass : (1/16:ℝ≥0∞)≤∑ i∈R₀,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)})
    (c : ℕ→ℝ) (hc : ∀ j,0<c j)
    (hTU : 2*T≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    let hn : 0<(I k).dim := zero_lt_two.trans_le (I k).dim_ge
    let h := (I k).pair
    let a := smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩
    let b := smoothGraphMap (I k).dim ⟨r.b k,(r.smooth k).2.2.1⟩
    let d := smoothGraphMap (I k).dim ⟨r.c₂ k,(r.smooth k).2.2.2⟩
    let M := actualAmplitudeMajorant hn (p k) h (r.scale_pos k) a b d
    ∃ O : CommonOrderObstacleFamily hn (p k) h (r.scale_pos k) (r.smooth k).2.1 L,
      (∀ j∈Finset.Icc 2 J,O.hasCoefficientBudget (Nmin k) j) ∧
      ∃ R : Finset ℕ,
        (R⊆R₀) ∧
        (∀ i∈R,i<Nmin k) ∧
        (∀ i∈R,i<O.N j) ∧
        (∀ i∈R,r.s k*(amplitudeLevel i)^2≤α) ∧
        ∃ hq : ∀ i∈R,∃ z∈commonOrderIndices J i O.N,weightedH2Value (p k) (O.source z).q≠0,
        ∃ Q : ℕ→CommonPhysicalSources hn (p k) h (r.s k) (ℕ×(ℕ×Bool)),
          (∀ i (hi : i∈R),Q i=(O.physicalSources J i c hc (hq i hi)).pruneZero) ∧
          (∀ i∈R,0<weighted (I k).ρ (O.retainedMarker j i (weightedH2Value (p k) M) K)) ∧
          let ctx i := O.retainedContext j i (weightedH2Value (p k) M) (Q i)
          let m := commonActivatedMass (I k).ρ R T K ctx
          let w := c j*(1/4:ℝ)^4
          let H := (3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
          ENNReal.ofReal (Real.log 2/96)*(1/32:ℝ≥0∞)≤
            m+ENNReal.ofReal (Real.log 2/96)*ENNReal.ofReal (6*α/(T*w)) ∧ m≤12*H := by
  intro hn h a b d M
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
  obtain ⟨O,hO⟩ := physical_orders_from_coefficient_orders I r p Nmin L J k hOrd
  have hj' : j∈Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨hj,hjJ⟩
  have hCo (j' : ℕ) (hi : j'∈Finset.Icc 2 J) : O.hasCoefficientBudget (Nmin k) j' := by
    refine ⟨zero_lt_two.trans_le (Finset.mem_Icc.mp hi).1,?_⟩
    exact hO j' hi
  let R := R₀.filter (fun i=>i<Nmin k)
  have hSub : R⊆R₀ := Finset.filter_subset _ _
  have hR (i : ℕ) (hi : i∈R) : i<Nmin k := (Finset.mem_filter.mp hi).2
  have hR' (i : ℕ) (hi : i∈R) : i<O.N j := (hR i hi).trans_le (hO j hj').1
  have hM0 : (1/16:ℝ≥0∞)≤∑ i∈R,ENNReal.ofReal (amplitudeLevel i)^2*
      weighted (I k).ρ {x|r.a k x∈Ico (amplitudeLevel i) (2*amplitudeLevel i)} := by
    exact hRmass.trans_eq (retained_amplitude_trim (weighted (I k).ρ) (r.a k) (Nmin k) R₀ hTop).symm
  have hBase' := hBase R hM0
  have hNorm : (∫⁻ x,ENNReal.ofReal ((r.a k x)^2) ∂weighted (I k).ρ)=1 := by
    have hInt : Integrable (fun x=>r.a k x^2) (weighted (I k).ρ) :=
      h.2.2.1.integrable ((r.smooth k).2.1.continuous.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>sq_nonneg _)]
    change ENNReal.ofReal (massSq (weighted (I k).ρ) (r.a k))=1
    rw [r.unit_mass k,ENNReal.ofReal_one]
  obtain ⟨S,hS,hq,Q,hQ,hPos,hRet,hMass⟩ := O.retained_activation_mass hj' R hR'
    (weightedH2Value (p k) M) hK hT hTs hα (fun i hi=>hR₀ i (hSub hi)) hNorm
      hBase' c hc hTU
  exact ⟨O,hCo,S,hS.trans hSub,fun i hi=>hR i (hS hi),fun i hi=>hR' i (hS hi),
    fun i hi=>hR₀ i (hSub (hS hi)),hq,Q,hQ,hPos,hMass⟩

end YauGap.Recovery
