module
public import R564R566.GridPhase
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {I:Type*} [Fintype I] [Nonempty I]

theorem finite_average_error (G:Finset I) (F:I→ℂ) (z:ℂ) (hF:∀i,‖F i‖≤1) (hz:‖z‖≤1)
    (hGood:∀i∈G,F i=z) (ε:ℝ) (hMass:1-ε≤(G.card:ℝ)/Fintype.card I) :
    ‖(∑i,F i)/Fintype.card I-z‖≤2*ε := by
  classical
  have hN:0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hNc:(Fintype.card I:ℂ)≠0 := by exact_mod_cast hN.ne'
  have h : (∑i,F i)/Fintype.card I-z=(∑i,(F i-z))/Fintype.card I := by
    rw [sum_sub_distrib (s:=(Finset.univ:Finset I)) (f:=F) (g:=fun _=>z),sum_const,card_univ,nsmul_eq_mul]
    field_simp [hNc] <;> ring
  rw [h,norm_div,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_of_nonneg hN.le]
  apply (div_le_iff₀ hN).mpr
  have h' : (∑i,(F i-z))=∑i∈univ\G,(F i-z) := by
    symm; apply sum_subset (s₁:=(Finset.univ:Finset I)\G) (s₂:=Finset.univ) (f:=fun i=>F i-z) sdiff_subset
    intro i hi hn
    have hiG : i∈G := by simpa [Finset.mem_sdiff] using hn
    rw [hGood _ hiG,sub_self]
  rw [h']
  refine (norm_sum_le ((Finset.univ:Finset I)\G) (fun i=>F i-z)).trans ?_
  have hB : ∀i,‖F i-z‖≤2 := fun i=>(norm_sub_le _ _).trans (by linarith [hF i])
  refine (sum_le_sum (fun i hi=>hB i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  have hm := (le_div_iff₀ hN).mp hMass
  linarith

theorem finite_grid_phase_average {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀)
    (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (hb:∀i,4*universalDigitBound m S i+1<b i) (hpos:∀i,0<b i)
    (h:∀j,Fin (m j)→ℤ) (hh:∀j,h j∈S j) (ε:ℝ)
    (hε:(∑i:Fin (blockOffset m N),(4*universalDigitBound m S i:ℝ)/b i)≤ε) :
    letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
    ‖(∫ω,phaseTestAt (blockPrefixCode m (radixPos b P₀) N h) ω ∂(periodicLaw (gridPattern (N:=N) hP hpos A B):Measure PhaseSymbolSpace))-
      circleCharacter (blockPrefixLabel m q N h)‖≤2*ε := by
  classical
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
  let G := gridGoodSet (H:=universalDigitBound m S) (m:=m) (N:=N) hP hpos
  rw [periodicLaw_integral _ _ (phaseTestAt_continuous _).measurable]
  have hm := gridGoodSet_mass (m:=m) (N:=N) hP hb
  have hMass : 1-ε≤(G.card:ℝ)/Fintype.card (ZMod (radixPos b P₀ (blockOffset m N))×ZMod (radixPos b P₀ (blockOffset m N))) := by
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    rw [←pow_two]
    exact (by linarith : 1-ε≤1-(∑i:Fin (blockOffset m N),(4*universalDigitBound m S i:ℝ)/b i)).trans hm
  have he := finite_average_error G (fun x=>phaseTestAt (blockPrefixCode m (radixPos b P₀) N h) (periodicConfiguration (gridPattern (N:=N) hP hpos A B) x))
      (circleCharacter (blockPrefixLabel m q N h)) (fun i=>le_of_eq (phaseTestAt_norm _ _)) (le_of_eq (circleCharacter_norm _))
      (fun x hx=>finiteGrid_phase_exact hP hpos S A B q hC h hh x.1 x.2 (mem_filter.mp hx).2) ε hMass
  simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using he

end PTZ.R564R566
