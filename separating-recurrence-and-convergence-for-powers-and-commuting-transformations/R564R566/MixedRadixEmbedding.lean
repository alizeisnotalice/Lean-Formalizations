module
public import R564R566.BlockEventLimit
public import R564R566.BlockOrdering
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction Topology
open MeasureTheory Filter Finset Set
namespace PTZ.R564R566

theorem cornerEvent_actual (n:ℤ) : cornerEvent n =
    originEvent ∩ planeShift (n,0) ⁻¹' originEvent ∩ planeShift (0,n) ⁻¹' originEvent := by
  ext ω
  simp [cornerEvent,originEvent,planeShift,and_assoc]

theorem phaseOrigin_norms (ω:PhaseSymbolSpace) : ‖phaseOrigin₀ ω‖=1 ∧ ‖phaseOrigin₁ ω‖=1 ∧ ‖phaseOrigin₂ ω‖=1 :=
  ⟨circleCharacter_norm _,circleCharacter_norm _,circleCharacter_norm _⟩

/-- Literal original mixed-radix embedding, using one positional system for all finite
    supported allowed block sequences and separate invariant compact phase/event laws. -/
theorem lemma_mixed_radix_embedding (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (h0:∀j,0∈S j)
    (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (F:ℕ→ℕ) (w ε:ℝ) (hw:0<w) (hw':w<1/3) (hε:0<ε) :
    ∃ b:ℕ→ℕ,∃ P₀:ℕ,0<P₀ ∧ (∀i,4*universalDigitBound m S i+1<b i) ∧
      (∀i,F i<radixPos b P₀ i) ∧
      (∀ N M:ℕ,∀ h g:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→allowedBlockPrefix m S M g→
        blockPrefixCode m (radixPos b P₀) N h=blockPrefixCode m (radixPos b P₀) M g→h=g) ∧
      (∃ν:ProbabilityMeasure EventSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν) ∧
        (1-ε)*(3*w^2/4)≤(ν:Measure EventSymbolSpace).real originEvent ∧
        ∀ N:ℕ,∀h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→3*w/2≤‖blockPrefixLabel m q N h‖→
          (ν:Measure EventSymbolSpace) (originEvent ∩ planeShift (blockPrefixCode m (radixPos b P₀) N h,0) ⁻¹' originEvent ∩
            planeShift (0,blockPrefixCode m (radixPos b P₀) N h) ⁻¹' originEvent)=0) ∧
      (∃ν:ProbabilityMeasure PhaseSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure PhaseSymbolSpace) ν) ∧
        (∀ω,‖phaseOrigin₀ ω‖=1 ∧ ‖phaseOrigin₁ ω‖=1 ∧ ‖phaseOrigin₂ ω‖=1) ∧
        ∀ N:ℕ,∀h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→
          ‖(∫ω,phaseOrigin₀ ω*phaseOrigin₁ (planeShift (blockPrefixCode m (radixPos b P₀) N h,0) ω)*
            phaseOrigin₂ (planeShift (0,blockPrefixCode m (radixPos b P₀) N h) ω) ∂(ν:Measure PhaseSymbolSpace))-
              circleCharacter (blockPrefixLabel m q N h)‖≤2*ε) := by
  obtain ⟨b,P₀,hP,hb,hF,hBudget,hInj⟩:=choose_block_encoding m S F (ε:=ε/2) (by positivity)
  refine ⟨b,P₀,hP,hb,hF,hInj,?_,?_⟩
  · obtain ⟨ν,hInv,hMass,hForbidden⟩:=radix_event_limit m b P₀ hP S h0 A B q hC hb w ε hw hw' hε (fun L=>(hBudget L).le)
    refine ⟨ν,hInv,hMass,?_⟩
    intro N h hh hLabel
    rw [←cornerEvent_actual]; exact hForbidden N h hh hLabel
  · obtain ⟨ν,hInv,hEstimate⟩:=radix_phase_limit m b P₀ hP S h0 A B q hC hb (ε/2) (fun L=>(hBudget L).le)
    refine ⟨ν,hInv,phaseOrigin_norms,?_⟩
    intro N h hh
    exact (hEstimate N h hh).trans (by linarith)

end PTZ.R564R566
