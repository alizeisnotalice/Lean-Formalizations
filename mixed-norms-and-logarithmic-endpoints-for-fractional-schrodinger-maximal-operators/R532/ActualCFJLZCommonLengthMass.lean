module
public import R532.ActualCFJLZCommonLength
public import R532.ActualCFJLZProjectionHighCountHalf

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem selectedPair_one_depth_injective (F:Finset FrequencyNode)(B:Set Plane)(G:Plane → Finset FrequencyNode)
    (code:FrequencyNode → Plane → ℕ)(n:ℕ)(z:Plane):
    Set.InjOn Prod.fst (↑((selectedPairRoster F n).filter (fun p=>z∈selectedPairSets B G code n p)):Set (FrequencyNode×ℕ)):=by
  intro p hp q hq h
  have hp':=Finset.mem_filter.mp hp
  have hq':=Finset.mem_filter.mp hq
  have H:Nat.pair n p.2=Nat.pair n q.2:=hp'.2.2.2.symm.trans (h ▸ hq'.2.2.2)
  have HH:=congrArg Nat.unpair H
  simp only [Nat.unpair_pair,Prod.mk.injEq,true_and] at HH
  exact Prod.ext h HH

theorem selectedPair_one_depth_count (F:Finset FrequencyNode)(B:Set Plane)(G:Plane → Finset FrequencyNode)
    (code:FrequencyNode → Plane → ℕ)(n:ℕ)(z:Plane):
    ((selectedPairRoster F n).filter (fun p=>z∈selectedPairSets B G code n p)).card ≤ (G z).card:=by
  let P:=(selectedPairRoster F n).filter (fun p=>z∈selectedPairSets B G code n p)
  have h:=selectedPair_one_depth_injective F B G code n z
  rw [←Finset.card_image_of_injOn h]
  exact Finset.card_le_card (by
    intro I hI
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hI
    exact (Finset.mem_filter.mp hp).2.2.1)

theorem selectedPair_mass_sum (μ:Measure Plane)[IsFiniteMeasure μ]
    (F:Finset FrequencyNode)(B:Set Plane)(hB:MeasurableSet B)(G:Plane → Finset FrequencyNode)
    (hGM:∀I,MeasurableSet {z|I∈G z})
    (code:FrequencyNode → Plane → ℕ)(hc:∀I,Measurable (code I))(hG:∀z∈B,G z⊆F)(N:ℕ)
    (hCode:∀z∈B,∀I∈G z,(Nat.unpair (code I z)).1<N∧
      (Nat.unpair (code I z)).2<2^(Nat.unpair (code I z)).1)
    (U:ℝ)(hU:0<U)(hL:∀z∈B,U ≤ (G z).card)(hUp:∀z∈B,(G z).card ≤ 2*U):
    U*μ.real B ≤ ∑n∈Finset.range N,∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p) ∧
      ∑n∈Finset.range N,∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p) ≤ 2*U*μ.real B:=by
  let f:=fun n p=> (selectedPairSets B G code n p).indicator (fun _:Plane=>(1:ℝ))
  have hI:∀n p,Integrable (f n p) μ:=fun n p=>(integrable_const _).indicator (selectedPairSets_measurable B hB G hGM code hc n p)
  have hInt:Integrable (fun z=>∑n∈Finset.range N,∑p∈selectedPairRoster F n,f n p z) μ:=
    integrable_finsetSum _ (fun n _=>integrable_finsetSum _ (fun p _=>hI n p))
  have hEq:(∫z,∑n∈Finset.range N,∑p∈selectedPairRoster F n,f n p z∂μ)=
      ∑n∈Finset.range N,∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p):=by
    rw [integral_finsetSum _ (fun n _=>integrable_finsetSum _ (fun p _=>hI n p))]
    apply Finset.sum_congr rfl
    intro n hn
    rw [integral_finsetSum _ (fun p _=>hI n p)]
    apply Finset.sum_congr rfl
    intro p hp
    unfold f
    rw [integral_indicator (selectedPairSets_measurable B hB G hGM code hc n p)]
    simp
  have hI₁:Integrable (B.indicator (fun _:Plane=>U)) μ:=(integrable_const _).indicator hB
  have hI₂:Integrable (B.indicator (fun _:Plane=>2*U)) μ:=(integrable_const _).indicator hB
  have hPoint:=selectedPair_sum_indicator F B G code hG N hCode
  have hLo:∀z,B.indicator (fun _:Plane=>U) z ≤ ∑n∈Finset.range N,∑p∈selectedPairRoster F n,f n p z:=by
    intro z
    have H:=hPoint z
    simp only [f,Set.indicator] 
    rw [H]
    by_cases hz:z∈B <;> simp [hz,hL]
  have hHi:∀z,(∑n∈Finset.range N,∑p∈selectedPairRoster F n,f n p z) ≤ B.indicator (fun _:Plane=>2*U) z:=by
    intro z
    have H:=hPoint z
    simp only [f,Set.indicator]
    rw [H]
    by_cases hz:z∈B <;> simp [hz,hUp]
  have L:=integral_mono hI₁ hInt hLo
  have U':=integral_mono hInt hI₂ hHi
  rw [hEq,integral_indicator hB] at L
  rw [hEq,integral_indicator hB] at U'
  simpa [Measure.real,mul_comm] using And.intro L U'

theorem selected_common_length_mass (μ:Measure Plane)[IsFiniteMeasure μ]
    (F:Finset FrequencyNode)(B:Set Plane)(hB:MeasurableSet B)(G:Plane → Finset FrequencyNode)
    (hGM:∀I,MeasurableSet {z|I∈G z})(code:FrequencyNode → Plane → ℕ)(hc:∀I,Measurable (code I))
    (hG:∀z∈B,G z⊆F)(N:ℕ)(hN:0<N)
    (hCode:∀z∈B,∀I∈G z,(Nat.unpair (code I z)).1<N∧
      (Nat.unpair (code I z)).2<2^(Nat.unpair (code I z)).1)
    (U:ℝ)(hU:0<U)(hL:∀z∈B,U ≤ (G z).card)(hUp:∀z∈B,(G z).card ≤ 2*U):
    ∃n<N, U*μ.real B/N ≤ ∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p) ∧
      ∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p) ≤ 2*U*μ.real B :=by
  have H:=selectedPair_mass_sum μ F B hB G hGM code hc hG N hCode U hU hL hUp
  let f:=fun n=>∑p∈selectedPairRoster F n,μ.real (selectedPairSets B G code n p)
  have hf:∀n,0 ≤ f n:=fun n=>Finset.sum_nonneg (fun _ _=>measureReal_nonneg)
  have hBig:∃n∈Finset.range N,U*μ.real B/N ≤ f n:=by
    by_contra! h
    have hh:=Finset.sum_lt_sum_of_nonempty (show (Finset.range N).Nonempty from ⟨0,Finset.mem_range.mpr hN⟩) h
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast hN.ne')] at hh
    exact (not_lt_of_ge H.1) hh
  obtain ⟨n,hn,hL⟩:=hBig
  exact ⟨n,Finset.mem_range.mp hn,hL,(Finset.single_le_sum (fun m hm=>hf m) hn).trans H.2⟩

end R532.CFJLZSelection
