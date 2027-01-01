module
public import R604.ActualSamplingGoodMonotone

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem actualSampleRadius_lt {n s r:ℕ} {a c t q:ℝ}
    (D:Fin s→FiberChainData n a c) (ht:t∈Ioo a c) (R:Fin r→Ambient n):
    actualSampleRadius D t R<q↔markerDistance a c t<q∨∃i:Fin r,actualNearestMarkerDistance D t (R i)<q:=by
  unfold actualSampleRadius
  have hLow:BddBelow (insert (markerDistance a c t) (Set.range (fun i=>actualNearestMarkerDistance D t (R i)))):=by
    refine ⟨0,?_⟩
    intro x hx
    rcases hx with h|⟨i,rfl⟩
    · exact h ▸ (markerDistance_pos ht).le
    · exact (actualNearestMarkerDistance_le_boundary D ht (R i)).1
  rw [csInf_lt_iff hLow ⟨_,mem_insert_self _ _⟩]
  constructor
  · rintro ⟨x,(rfl|⟨i,rfl⟩),hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨i,hx⟩
  · rintro (h|⟨i,hi⟩)
    · exact ⟨_,mem_insert_self _ _,h⟩
    · exact ⟨_,mem_insert_of_mem _ (mem_range_self _),hi⟩

theorem actualSampleRadius_measurable {n s r:ℕ} {a c t:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (ht:t∈Ioo a c):
    Measurable (actualSampleRadius (r:=r) D t):=by
  apply measurable_of_Iio
  intro q
  have hEq:actualSampleRadius (r:=r) D t ⁻¹' Iio q=
    {R:Fin r→Ambient n|markerDistance a c t<q}∪
      ⋃i:Fin r,{R:Fin r→Ambient n|actualNearestMarkerDistance D t (R i)<q}:=by
    ext R
    change actualSampleRadius D t R<q↔_
    rw [actualSampleRadius_lt D ht R]
    simp
  rw [hEq]
  have H:MeasurableSet {R:Fin r→Ambient n|markerDistance a c t<q}:=by
    by_cases h:markerDistance a c t<q <;> simp [h]
  exact H.union (MeasurableSet.iUnion (fun i=>measurableSet_lt
    ((actualNearestMarkerDistance_measurable D hac t).comp (measurable_pi_apply i)) measurable_const))

theorem actualSampleBadMass_measurable {n s r:ℕ} {a c t:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (ht:t∈Ioo a c)
    (μ:Measure (Ambient n)) [IsProbabilityMeasure μ]:
    Measurable (fun R:Fin r→Ambient n=>μ (actualFiberMarkBad D t (actualSampleRadius D t R))):=by
  let S:Set ((Fin r→Ambient n)×Ambient n):=
    {p|actualNearestMarkerDistance D t p.2<actualSampleRadius D t p.1}
  have hS:MeasurableSet S:=measurableSet_lt ((actualNearestMarkerDistance_measurable D hac t).comp measurable_snd)
    ((actualSampleRadius_measurable D hac ht).comp measurable_fst)
  have hMeas:Measurable (fun p:(Fin r→Ambient n)×Ambient n=>S.indicator (fun _=>(1:ℝ≥0∞)) p):=
    measurable_const.indicator hS
  have hMeas':Measurable (fun R:Fin r→Ambient n=>∫⁻ξ,S.indicator (fun _=>(1:ℝ≥0∞)) (R,ξ)∂μ):=
    hMeas.lintegral_prod_right'
  have hEq:∀R:Fin r→Ambient n,(∫⁻ξ,S.indicator (fun _=>(1:ℝ≥0∞)) (R,ξ)∂μ)=
      μ (actualFiberMarkBad D t (actualSampleRadius D t R)):=by
    intro R
    have H:∀ξ:Ambient n,(R,ξ)∈S↔ξ∈actualFiberMarkBad D t (actualSampleRadius D t R):=
      fun ξ=>actualNearestMarkerDistance_lt_boundary_mark D ht (actualSampleRadius_bounds D ht R).2.1 ξ
    have hInd:(fun ξ:Ambient n=>S.indicator (fun _=>(1:ℝ≥0∞)) (R,ξ))=
      (actualFiberMarkBad D t (actualSampleRadius D t R)).indicator (fun _=>1):=by
      funext ξ
      by_cases h:ξ∈actualFiberMarkBad D t (actualSampleRadius D t R)
      · rw [indicator_of_mem ((H ξ).mpr h),indicator_of_mem h]
      · rw [indicator_of_notMem (fun h'=>h ((H ξ).mp h')),indicator_of_notMem h]
    rw [hInd,lintegral_indicator (actualFiberMarkBad_measurable D hac _ _),lintegral_const,one_mul,Measure.restrict_apply_univ]
  simpa only [hEq] using hMeas'

/-- Summing over the original at-most-N finite labels, the expected
total physical bad-frequency mass is ≤#labels/(r+1). Each label
may have a different actual prepared chain and fiber. -/
theorem actualSampling_total_bad_mass {α:Type*} {n s r:ℕ} (E:Finset α)
    (a c t:α→ℝ) (D:∀z,Fin s→FiberChainData n (a z) (c z))
    (hac:∀z∈E,a z<c z) (ht:∀z∈E,t z∈Ioo (a z) (c z))
    (μ:Measure (Ambient n)) [IsProbabilityMeasure μ]:
    (∫⁻R:Fin r→Ambient n,∑z∈E,μ (actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R))∂Measure.pi (fun _=>μ))≤
      (E.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹:=by
  rw [lintegral_finsetSum _ (fun z hz=>actualSampleBadMass_measurable (D z) (hac z hz) (ht z hz) μ)]
  exact (Finset.sum_le_sum (fun z hz=>actual_sample_marker_probability (D z) (hac z hz) (ht z hz) μ)).trans_eq
    (by simp [nsmul_eq_mul])

end
end R604
