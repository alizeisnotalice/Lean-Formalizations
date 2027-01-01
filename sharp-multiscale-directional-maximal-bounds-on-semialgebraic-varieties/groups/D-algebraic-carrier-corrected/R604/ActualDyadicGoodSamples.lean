module
public import R604.ActualDyadicPhysicalGroups
public import R604.ActualDyadicSharedProjection

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_one_sample_good_columns_ae {n s E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell 1 n s E α)(col:ℕ→α)
    (f:AmbientL2 n)(hf:f≠0):
    let ρ:= (actualSpectralProbability f).prod conflictUniformPriority
    ∀ᵐx:(Fin r→Ambient n×ℝ)∂Measure.pi (fun _=>ρ),
      (∀j:ℕ,∀i:Fin r,actualFiberMarkers (P.D (col j)) (x i).1=
        {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)<P.c (col j)∧
          orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)=u})∧
      ∀z,P.t z∉actualIndexedMarkerSet (P.D z) x:=by
  dsimp only
  let μ:=actualSpectralProbability f
  let ρ:=μ.prod conflictUniformPriority
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let C:=P.reindex col
  have hR:∀ᵐξ∂μ,∀j:ℕ,actualFiberMarkers (P.D (col j)) ξ=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) ξ (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) ξ (m.val+1)=u}:=
    ae_all_iff.mpr (fun j=>(actualSpectralProbability_ac f).ae_le (orderedMarkerHeight_roster_ae (P.D (col j)) (P.hac (col j))))
  have hA:∀ᵐξ∂μ,∀z:α,P.t z∉actualFiberMarkers (P.D z) ξ:=
    ae_all_iff.mpr (fun z=>(actualSpectralProbability_ac f).ae_le (actualFiberMarkers_avoid_ae (P.D z) (P.hac z) (P.ht z)))
  have h1:∀ᵐw:Ambient n×ℝ∂ρ,(∀j:ℕ,actualFiberMarkers (P.D (col j)) w.1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) w.1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) w.1 (m.val+1)=u})∧∀z:α,P.t z∉actualFiberMarkers (P.D z) w.1:=
    measurePreserving_fst.quasiMeasurePreserving.ae (hR.and hA)
  have hAll:∀ᵐx:Fin r→Ambient n×ℝ∂Measure.pi (fun _=>ρ),∀i:Fin r,
      (∀j:ℕ,actualFiberMarkers (P.D (col j)) (x i).1=
      {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)<P.c (col j)∧
        orderedMarkerHeight (P.D (col j)) (x i).1 (m.val+1)=u})∧∀z:α,P.t z∉actualFiberMarkers (P.D z) (x i).1:=
    ae_all_iff.mpr (fun i=>(measurePreserving_eval (fun _:Fin r=>ρ) i).quasiMeasurePreserving.ae h1)
  filter_upwards [hAll] with x hX
  refine ⟨fun j i=>(hX i).1 j,fun z=>?_⟩
  unfold actualIndexedMarkerSet
  intro h
  rcases h with h|h|h
  · exact (P.ht z).1.ne h.symm
  · exact (P.ht z).2.ne h
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact (hX i).2 z hi

/-- The exact hypotheses for deterministic old/new physical grouping
hold for almost every genuine independent pair of spectral samples. -/
theorem actual_dyadic_good_columns_ae {n s E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell 1 n s E α)(col:ℕ→α)(f:AmbientL2 n)(hf:f≠0):
    let ρ:= (actualSpectralProbability f).prod conflictUniformPriority
    let ν:=Measure.pi (fun _:Fin r=>ρ)
    ∀ᵐw:(Fin r→Ambient n×ℝ)×(Fin r→Ambient n×ℝ)∂ν.prod ν,
      (∀j:ℕ,∀i:Fin r,actualFiberMarkers (P.D (col j)) (w.1 i).1=
        {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (w.1 i).1 (m.val+1)<P.c (col j)∧
          orderedMarkerHeight (P.D (col j)) (w.1 i).1 (m.val+1)=u})∧
      (∀j:ℕ,∀i:Fin r,actualFiberMarkers (P.D (col j)) (w.2 i).1=
        {u|∃m:Fin (s*(n+1)^2),orderedMarkerHeight (P.D (col j)) (w.2 i).1 (m.val+1)<P.c (col j)∧
          orderedMarkerHeight (P.D (col j)) (w.2 i).1 (m.val+1)=u})∧
      (∀z,P.t z∉actualIndexedMarkerSet (P.D z) w.1)∧
      (∀z,P.t z∉actualIndexedMarkerSet (P.D z) (fullMarkSample w.1 w.2)):=by
  dsimp only
  let μ:=actualSpectralProbability f
  let ρ:=μ.prod conflictUniformPriority
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let ν:=Measure.pi (fun _:Fin r=>ρ)
  have H:=actual_one_sample_good_columns_ae (r:=r) P col f hf
  have H₀:= (measurePreserving_fst (μ:=ν) (ν:=ν)).quasiMeasurePreserving.ae H
  have H₁:= (measurePreserving_snd (μ:=ν) (ν:=ν)).quasiMeasurePreserving.ae H
  filter_upwards [H₀,H₁] with w h₀ h₁
  refine ⟨h₀.1,h₁.1,h₀.2,fun z=>?_⟩
  intro h
  unfold actualIndexedMarkerSet at h
  rcases h with h|h|h
  · exact (P.ht z).1.ne h.symm
  · exact (P.ht z).2.ne h
  · obtain ⟨i,hi⟩:=mem_iUnion.mp h
    cases i with
    | inl i=>exact h₀.2 z (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hi⟩)))
    | inr i=>exact h₁.2 z (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_iUnion.mpr ⟨i,hi⟩)))

end
end R604
