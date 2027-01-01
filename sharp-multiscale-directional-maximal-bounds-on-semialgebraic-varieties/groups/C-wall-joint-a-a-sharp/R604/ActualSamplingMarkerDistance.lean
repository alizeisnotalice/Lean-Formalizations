module
public import R604.ActualSamplingExpectation

@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology
noncomputable section

def actualFiberMarkers {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (ξ:Ambient n):Set ℝ:=
  {u|u∈Ioo a c ∧ ∃i:Fin s,∃j≤min (D i).b 1,⟪ξ,chainExtended (D i) j u⟫_ℝ=0}

def actualFiberMarkBad {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t ρ:ℝ):Set (Ambient n):=
  {ξ|∃u∈actualFiberMarkers D ξ,|u-t|<ρ}

theorem actualFiberMarkBad_measurable {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (hac:a<c) (t ρ:ℝ):MeasurableSet (actualFiberMarkBad D t ρ):=by
  have hEq:actualFiberMarkBad D t ρ=
    ⋃i:Fin s,fiberFrequencyBad (min (D i).b 1) (chainExtended (D i)) (max a (t-ρ)) (min c (t+ρ)):=by
    ext ξ
    constructor
    · rintro ⟨u,⟨hu,i,j,hj,hz⟩,hAbs⟩
      have H:=abs_lt.mp hAbs
      refine mem_iUnion.mpr ⟨i,j,hj,u,⟨max_lt hu.1 (by linarith [H.1]),lt_min hu.2 (by linarith [H.2])⟩,hz⟩
    · intro h
      obtain ⟨i,j,hj,u,hu,hz⟩:=mem_iUnion.mp h
      have HL:=lt_of_le_of_lt (le_max_left _ _) hu.1
      have HL':=lt_of_le_of_lt (le_max_right _ _) hu.1
      have HR:=hu.2.trans_le (min_le_left _ _)
      have HR':=hu.2.trans_le (min_le_right _ _)
      exact ⟨u,⟨⟨HL,HR⟩,i,j,hj,hz⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun i=>fiberFrequencyBad_measurable _ _ (fun j _=>chainExtended_continuous (D i) hac j) _ _)

def actualNearestMarkerDistance {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t:ℝ) (ξ:Ambient n):ℝ:=
  sInf ((fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D ξ)))

theorem actualNearestMarkerDistance_lt {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t ρ:ℝ) (ξ:Ambient n):
    actualNearestMarkerDistance D t ξ<ρ↔ |a-t|<ρ∨ |c-t|<ρ∨ ξ∈actualFiberMarkBad D t ρ:=by
  unfold actualNearestMarkerDistance
  have hNE:((fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D ξ))).Nonempty:=
    ⟨|a-t|,⟨a,mem_insert _ _,rfl⟩⟩
  have hLower:BddBelow ((fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D ξ))) :=
    ⟨0,fun y ⟨u,_,hy⟩=>hy ▸ abs_nonneg _⟩
  rw [csInf_lt_iff hLower hNE]
  constructor
  · rintro ⟨y,⟨u,hu,rfl⟩,hy⟩
    rcases hu with h|h|h
    · exact Or.inl (by simpa [h] using hy)
    · exact Or.inr (Or.inl (by simpa [h] using hy))
    · exact Or.inr (Or.inr ⟨u,h,hy⟩)
  · rintro (h|h|⟨u,hu,h⟩)
    · exact ⟨_,⟨a,mem_insert _ _,rfl⟩,h⟩
    · exact ⟨_,⟨c,mem_insert_of_mem _ (mem_insert _ _),rfl⟩,h⟩
    · exact ⟨_,⟨u,mem_insert_of_mem _ (mem_insert_of_mem _ hu),rfl⟩,h⟩

theorem actualNearestMarkerDistance_measurable {n s:ℕ} {a c:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (t:ℝ):
    Measurable (actualNearestMarkerDistance D t):=by
  apply measurable_of_Iio
  intro ρ
  have hEq:(actualNearestMarkerDistance D t) ⁻¹' Iio ρ=
    {ξ:Ambient n | |a-t|<ρ}∪{ξ:Ambient n | |c-t|<ρ}∪actualFiberMarkBad D t ρ:=by
    ext ξ
    change actualNearestMarkerDistance D t ξ<ρ↔_
    rw [actualNearestMarkerDistance_lt]
    simp only [mem_union,mem_setOf_eq,or_assoc]
  rw [hEq]
  have hA:MeasurableSet {ξ:Ambient n | |a-t|<ρ}:=by by_cases h:|a-t|<ρ <;> simp [h]
  have hC:MeasurableSet {ξ:Ambient n | |c-t|<ρ}:=by by_cases h:|c-t|<ρ <;> simp [h]
  exact (hA.union hC).union (actualFiberMarkBad_measurable D hac t ρ)

theorem actualNearestMarkerDistance_le_boundary {n s:ℕ} {a c t:ℝ}
    (D:Fin s→FiberChainData n a c) (ht:t∈Ioo a c) (ξ:Ambient n):
    0≤actualNearestMarkerDistance D t ξ∧actualNearestMarkerDistance D t ξ≤markerDistance a c t:=by
  unfold actualNearestMarkerDistance
  let S:=(fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D ξ))
  have hA:|a-t|∈S:=⟨a,mem_insert _ _,rfl⟩
  have hC:|c-t|∈S:=⟨c,mem_insert_of_mem _ (mem_insert _ _),rfl⟩
  have hNE:S.Nonempty:=⟨_,hA⟩
  have hLow:∀y∈S,0≤y:=by
    intro y hy
    obtain ⟨u,hu,h⟩:=hy
    rw [←h]
    exact abs_nonneg _
  have hLower:BddBelow S:=⟨0,hLow⟩
  change 0≤sInf S∧sInf S≤_
  refine ⟨le_csInf hNE hLow,le_min ?_ ?_⟩
  · calc
      _≤|a-t|:=csInf_le hLower hA
      _=_:=by rw [abs_of_neg (sub_neg.mpr ht.1),neg_sub]
  · calc
      _≤|c-t|:=csInf_le hLower hC
      _=_:=abs_of_pos (sub_pos.mpr ht.2)

theorem actualNearestMarkerDistance_lt_boundary_mark {n s:ℕ} {a c t ρ:ℝ}
    (D:Fin s→FiberChainData n a c) (ht:t∈Ioo a c) (hρ:ρ≤markerDistance a c t) (ξ:Ambient n):
    actualNearestMarkerDistance D t ξ<ρ↔ξ∈actualFiberMarkBad D t ρ:=by
  rw [actualNearestMarkerDistance_lt,abs_of_neg (sub_neg.mpr ht.1),neg_sub,abs_of_pos (sub_pos.mpr ht.2)]
  have hL:¬t-a<ρ:=not_lt_of_ge (hρ.trans (min_le_left _ _))
  have hR:¬c-t<ρ:=not_lt_of_ge (hρ.trans (min_le_right _ _))
  simp [hL,hR]

end
end R604
