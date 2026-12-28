module
public import R552.ActualSmallForwardMass
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallForwardA_mass {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2) :
    Integrable (smallForwardA n hn p) ∧
      (∫ y,smallForwardA n hn p y)≤(n+1:ℝ)*smallForwardC n p := by
  let A := smallForwardA n hn p
  obtain ⟨hi,hm⟩ := smallForwardA_mass_half hn p hp
  have hIci : IntegrableOn A (Ici 0) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have H := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding).2 hIci
  have hIic : IntegrableOn A (Iic 0) := by
    change IntegrableOn (fun y=>A (-y)) ((fun y:ℝ=> -y) ⁻¹' Ici 0) at H
    simpa [A,smallForwardA_even,neg_preimage,neg_Ici] using H
  have hI := hIic.union hi
  rw [Iic_union_Ioi] at hI
  refine ⟨by simpa using hI,?_⟩
  have hEq : ∫ y in Iic 0,A y=∫ y in Ioi 0,A y := by
    simpa [A,smallForwardA_even] using (integral_comp_neg_Iic 0 A)
  change (∫ y,A y)≤_
  rw [←setIntegral_univ,←Iic_union_Ioi (a:=(0:ℝ)),setIntegral_union (show Disjoint (Iic (0:ℝ)) (Ioi (0:ℝ)) from Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hi,hEq]
  linarith
end R552
