module
public import R564R566.GridAverage
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction Topology
open MeasureTheory Filter Finset Set
namespace PTZ.R564R566

theorem blockCircuit_zero (m:ℕ→ℕ) (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m)
    (hC:BlockCircuit m S A B q) (h0:∀j,0∈S j) (j:ℕ) : q j 0=0 := by
  have h:=hC j 0 (h0 j) 0 0
  simpa using h.symm

theorem blockPrefixLabel_stable (m:ℕ→ℕ) (q:CircleBlockLabels m) (h0:∀j,q j 0=0) {N M:ℕ} (hNM:N≤M)
    (h:∀j,Fin (m j)→ℤ) (hh:∀j≥N,h j=0) : blockPrefixLabel m q N h=blockPrefixLabel m q M h := by
  unfold blockPrefixLabel
  rw [Fin.sum_univ_eq_sum_range (fun j=>q j (h j)) N,Fin.sum_univ_eq_sum_range (fun j=>q j (h j)) M]
  apply sum_subset (range_mono hNM)
  intro j hj hn
  rw [hh j (by simpa using hn),h0]

def blockPhaseLaw (m b:ℕ→ℕ) (P₀:ℕ) (hP:0<P₀) (hpos:∀i,0<b i) (A B:CircleBlockFunctions m) (N:ℕ) : ProbabilityMeasure PhaseSymbolSpace := by
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
  exact periodicLaw (gridPattern (N:=N) hP hpos A B)

theorem blockPhaseLaw_invariant (m b:ℕ→ℕ) (P₀:ℕ) (hP:0<P₀) (hpos:∀i,0<b i) (A B:CircleBlockFunctions m) (N:ℕ) (h:ℤ×ℤ) :
    (blockPhaseLaw m b P₀ hP hpos A B N).map (planeShift h)=blockPhaseLaw m b P₀ hP hpos A B N := by
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
  exact periodicLaw_invariant (gridPattern (N:=N) hP hpos A B) h

theorem radix_phase_limit (m b:ℕ→ℕ) (P₀:ℕ) (hP:0<P₀) (S:∀j,Finset (Fin (m j)→ℤ)) (h0:∀j,0∈S j)
    (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (hb:∀i,4*universalDigitBound m S i+1<b i) (ε:ℝ)
    (hBudget:∀L,(∑i∈range L,(4*universalDigitBound m S i:ℝ)/b i)≤ε) :
    ∃ν:ProbabilityMeasure PhaseSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure PhaseSymbolSpace) ν) ∧
      ∀ N:ℕ,∀ h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→
        ‖(∫ω,phaseTestAt (blockPrefixCode m (radixPos b P₀) N h) ω ∂(ν:Measure PhaseSymbolSpace))-
          circleCharacter (blockPrefixLabel m q N h)‖≤2*ε := by
  classical
  have hpos:∀i,0<b i := fun i=>by have hh:=hb i; omega
  letI : SecondCountableTopology UnitAddCircle := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).secondCountableTopology
  let μ:=blockPhaseLaw m b P₀ hP hpos A B
  obtain ⟨ν,φ,hφ,hlim,hInv⟩:=probability_invariant_subseq (planeShift (K:=UnitAddCircle×UnitAddCircle))
      planeShift_continuous μ (blockPhaseLaw_invariant m b P₀ hP hpos A B)
  refine ⟨ν,hInv,?_⟩
  intro N h hh
  apply probability_limit_complex_bound hlim (phaseTestBCF (blockPrefixCode m (radixPos b P₀) N h))
    (circleCharacter (blockPrefixLabel m q N h)) (2*ε)
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro n hn
  have hn' : N≤φ n := hn.trans (hφ.id_le n)
  have hPcode:=blockPrefixCode_stable m (radixPos b P₀) hn' h hh.2
  have hPlabel:=blockPrefixLabel_stable m q (blockCircuit_zero m S A B q hC h0) hn' h hh.2
  rw [hPcode,hPlabel]
  change ‖(∫ω,phaseTestAt (blockPrefixCode m (radixPos b P₀) (φ n) h) ω ∂(μ (φ n):Measure PhaseSymbolSpace))-
      circleCharacter (blockPrefixLabel m q (φ n) h)‖≤2*ε
  exact finite_grid_phase_average hP S A B q hC hb hpos h hh.1 ε
    (by rw [Fin.sum_univ_eq_sum_range (fun i=>(4*universalDigitBound m S i:ℝ)/b i)]; exact hBudget _)

end PTZ.R564R566
