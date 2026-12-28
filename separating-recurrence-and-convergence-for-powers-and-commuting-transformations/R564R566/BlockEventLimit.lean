module
public import R564R566.GridEvent
public import R564R566.BlockPhaseLimit
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal BoundedContinuousFunction Topology
open MeasureTheory Filter Finset Set
namespace PTZ.R564R566

theorem cornerTest_integral_eq_measure (ν:ProbabilityMeasure EventSymbolSpace) (n:ℤ) :
    (∫ω,cornerTest n ω ∂(ν:Measure EventSymbolSpace))=(ν:Measure EventSymbolSpace).real (cornerEvent n) := by
  simp_rw [cornerTest_indicator]
  exact eventIndicator_integral (cornerEvent_measurable n)

theorem finite_periodic_origin_mass {M:ℕ} [NeZero M] (E:Finset (ZMod M×ZMod M)) :
    ((periodicLaw (boolPattern E):ProbabilityMeasure EventSymbolSpace):Measure EventSymbolSpace).real originEvent=(E.card:ℝ)/(M:ℝ)^2 := by
  classical
  rw [originEvent_eq,←cornerTest_integral_eq_measure,periodicLaw_integral_real _ _ (cornerTest_continuous _).measurable]
  have he : (∑x:ZMod M×ZMod M,cornerTest 0 (periodicConfiguration (boolPattern E) x))=(E.card:ℝ) := by
    calc
      _ = ∑x:ZMod M×ZMod M,if x∈E then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro x hx; cases x; rw [cornerTest_periodic]; simp
      _ = _ := by simp [←sum_filter]
  rw [he]

theorem finite_event_law {m b:ℕ→ℕ} {P₀ N:ℕ} (hP:0<P₀)
    (S:∀j,Finset (Fin (m j)→ℤ)) (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (hb:∀i,4*universalDigitBound m S i+1<b i) (hpos:∀i,0<b i) (w ε:ℝ) (hw:0<w) (hw':w<1/3) (hε:0<ε)
    (hBudget:(∑i:Fin (blockOffset m N),(4*universalDigitBound m S i:ℝ)/b i)≤ε/2) :
    ∃ ν:ProbabilityMeasure EventSymbolSpace,(∀h:ℤ×ℤ,ν.map (planeShift h)=ν) ∧
      (1-ε)*(3*w^2/4)≤(ν:Measure EventSymbolSpace).real originEvent ∧
      ∀h:∀j,Fin (m j)→ℤ,(∀j,h j∈S j)→3*w/2≤‖blockPrefixLabel m q N h‖→
      (ν:Measure EventSymbolSpace).real (cornerEvent (blockPrefixCode m (radixPos b P₀) N h))=0 := by
  classical
  letI : NeZero (radixPos b P₀ (blockOffset m N)) := ⟨(radixPos_pos hP hpos _).ne'⟩
  let G := gridGoodSet (H:=universalDigitBound m S) (m:=m) (N:=N) hP hpos
  have hg := gridGoodSet_mass (m:=m) (N:=N) hP hb
  have hMass : 1-ε/2≤(G.card:ℝ)/Fintype.card (ZMod (radixPos b P₀ (blockOffset m N))×ZMod (radixPos b P₀ (blockOffset m N))) := by
    simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
    rw [←pow_two]
    exact (by linarith : 1-ε/2≤1-(∑i:Fin (blockOffset m N),(4*universalDigitBound m S i:ℝ)/b i)).trans hg
  obtain ⟨center,hCenter⟩:=translatedGoodSet_exists G (gridPattern hP hpos A B) hw hw' hε hMass
  let E := translatedGoodSet G (gridPattern hP hpos A B) w center
  let ν := periodicLaw (boolPattern E)
  refine ⟨ν,fun h=>periodicLaw_invariant _ _,?_,?_⟩
  · rw [finite_periodic_origin_mass]
    simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_two] using hCenter
  · intro h hh hForbidden
    rw [←cornerTest_integral_eq_measure,periodicLaw_integral_real _ _ (cornerTest_continuous _).measurable]
    have hz : ∀x:ZMod (radixPos b P₀ (blockOffset m N))×ZMod (radixPos b P₀ (blockOffset m N)),
        cornerTest (blockPrefixCode m (radixPos b P₀) N h) (periodicConfiguration (boolPattern E) x)=0 := by
      rintro ⟨x,y⟩
      exact finiteGrid_corner_forbidden hP hpos S A B q hC h hh w center x y hForbidden
    simp [hz]

theorem radix_event_limit (m b:ℕ→ℕ) (P₀:ℕ) (hP:0<P₀) (S:∀j,Finset (Fin (m j)→ℤ)) (h0:∀j,0∈S j)
    (A B:CircleBlockFunctions m) (q:CircleBlockLabels m) (hC:BlockCircuit m S A B q)
    (hb:∀i,4*universalDigitBound m S i+1<b i) (w ε:ℝ) (hw:0<w) (hw':w<1/3) (hε:0<ε)
    (hBudget:∀L,(∑i∈range L,(4*universalDigitBound m S i:ℝ)/b i)≤ε/2) :
    ∃ν:ProbabilityMeasure EventSymbolSpace,(∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure EventSymbolSpace) ν) ∧
      (1-ε)*(3*w^2/4)≤(ν:Measure EventSymbolSpace).real originEvent ∧
      ∀ N:ℕ,∀ h:∀j,Fin (m j)→ℤ,allowedBlockPrefix m S N h→3*w/2≤‖blockPrefixLabel m q N h‖→
         (ν:Measure EventSymbolSpace) (cornerEvent (blockPrefixCode m (radixPos b P₀) N h))=0 := by
  classical
  have hpos:∀i,0<b i := fun i=>by have hh:=hb i; omega
  have he : ∀N:ℕ,∃ ν:ProbabilityMeasure EventSymbolSpace,(∀h:ℤ×ℤ,ν.map (planeShift h)=ν) ∧
      (1-ε)*(3*w^2/4)≤(ν:Measure EventSymbolSpace).real originEvent ∧
      ∀h:∀j,Fin (m j)→ℤ,(∀j,h j∈S j)→3*w/2≤‖blockPrefixLabel m q N h‖→
      (ν:Measure EventSymbolSpace).real (cornerEvent (blockPrefixCode m (radixPos b P₀) N h))=0 := by
    intro N
    exact finite_event_law hP S A B q hC hb hpos w ε hw hw' hε
      (by rw [Fin.sum_univ_eq_sum_range (fun i=>(4*universalDigitBound m S i:ℝ)/b i)]; exact hBudget _)
  choose μ hμ using he
  obtain ⟨ν,φ,hφ,hlim,hInv⟩:=probability_invariant_subseq (planeShift (K:=Bool)) planeShift_continuous μ (fun N h=>(hμ N).1 h)
  refine ⟨ν,hInv,?_,?_⟩
  · rw [originEvent_eq,←cornerTest_integral_eq_measure]
    apply probability_limit_bound hlim (cornerTestBCF 0) _
    refine Eventually.of_forall (fun n=>?_)
    rw [show (cornerTestBCF 0 : EventSymbolSpace→ℝ)=cornerTest 0 from rfl,cornerTest_integral_eq_measure,←originEvent_eq]
    exact (hμ (φ n)).2.1
  · intro N h hh hForbidden
    have hz : (ν:Measure EventSymbolSpace).real (cornerEvent (blockPrefixCode m (radixPos b P₀) N h))≤0 := by
      have hBound := probability_limit_bound hlim (-(cornerTestBCF (blockPrefixCode m (radixPos b P₀) N h))) 0 ?_
      · change 0≤∫ω,-cornerTest (blockPrefixCode m (radixPos b P₀) N h) ω ∂(ν:Measure EventSymbolSpace) at hBound
        rw [integral_neg,cornerTest_integral_eq_measure] at hBound
        linarith
      · refine eventually_atTop.mpr ⟨N,?_⟩
        intro n hn
        have hn':N≤φ n := hn.trans (hφ.id_le n)
        have hcode:=blockPrefixCode_stable m (radixPos b P₀) hn' h hh.2
        have hlabel:=blockPrefixLabel_stable m q (blockCircuit_zero m S A B q hC h0) hn' h hh.2
        rw [hcode]
        change 0≤∫ω,-cornerTest (blockPrefixCode m (radixPos b P₀) (φ n) h) ω ∂(μ (φ n):Measure EventSymbolSpace)
        rw [integral_neg,cornerTest_integral_eq_measure,(hμ (φ n)).2.2 h hh.1 (hlabel ▸ hForbidden),neg_zero]
    have he := le_antisymm hz ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top _ _)

end PTZ.R564R566
