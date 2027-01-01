module
public import R604.ActualSamplingMarkerFinite

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

def actualSampleMarkerSet {n s r:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (R:Fin r→Ambient n):Set ℝ:=
  insert a (insert c (⋃i:Fin r,actualFiberMarkers D (R i)))

theorem actualSampleRadius_eq_nearest {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (ht:t∈Ioo a c) (R:Fin r→Ambient n):
    actualSampleRadius D t R=sInf ((fun u:ℝ=>|u-t|) '' actualSampleMarkerSet D R):=by
  let S:=((fun u:ℝ=>|u-t|) '' actualSampleMarkerSet D R)
  let A:=actualSampleRadius D t R
  have hS:∀x∈S,0≤x:=by intro x hx;obtain ⟨u,hu,h⟩:=hx;rw [←h];exact abs_nonneg _
  have hA:|a-t|∈S:=⟨a,mem_insert_self _ _,rfl⟩
  have hC:|c-t|∈S:=⟨c,mem_insert_of_mem _ (mem_insert_self _ _),rfl⟩
  have hNE:S.Nonempty:=⟨_,hA⟩
  have hBd:BddBelow S:=⟨0,hS⟩
  have H:=actualSampleRadius_bounds D ht R
  have h1:∀i:Fin r,∀u∈actualFiberMarkers D (R i),actualNearestMarkerDistance D t (R i)≤|u-t|:=by
    intro i u hu
    apply csInf_le
    · refine ⟨0,?_⟩
      intro x hx
      obtain ⟨v,hv,h⟩:=hx
      rw [←h]
      exact abs_nonneg _
    · exact ⟨u,mem_insert_of_mem _ (mem_insert_of_mem _ hu),rfl⟩
  apply le_antisymm
  · apply le_csInf hNE
    rintro x ⟨u,hu,rfl⟩
    rcases hu with ha|hc|hm
    · rw [ha]
      change _≤|a-t|
      rw [abs_of_neg (sub_neg.mpr ht.1),neg_sub]
      exact H.2.1.trans (min_le_left _ _)
    · rw [hc]
      change _≤|c-t|
      rw [abs_of_pos (sub_pos.mpr ht.2)]
      exact H.2.1.trans (min_le_right _ _)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hm
      exact (H.2.2 i).trans (h1 i u hi)
  · unfold actualSampleRadius
    apply le_csInf ⟨_,mem_insert_self _ _⟩
    intro x hx
    rcases hx with h|⟨i,rfl⟩
    · rw [h]
      apply le_min
      · exact (csInf_le hBd hA).trans_eq (by rw [abs_of_neg (sub_neg.mpr ht.1),neg_sub])
      · exact (csInf_le hBd hC).trans_eq (abs_of_pos (sub_pos.mpr ht.2))
    · unfold actualNearestMarkerDistance
      apply le_csInf (s:=((fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D (R i))))) ⟨|a-t|,⟨a,mem_insert_self _ _,rfl⟩⟩
      rintro y ⟨u,hu,rfl⟩
      apply csInf_le hBd
      refine ⟨u,?_ ,rfl⟩
      rcases hu with ha|hc|hm
      · exact Or.inl ha
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i,hm⟩))

/-- A genuine nearest sampled point exists at a positive distance,
with no smaller mark, for almost every actual input-spectral sample. -/
theorem actualSample_nearest_ae {n s r:ℕ} {a c t:ℝ} (D:Fin s→FiberChainData n a c)
    (hac:a<c) (ht:t∈Ioo a c) (f:AmbientL2 n) (hf:f≠0):
    ∀ᵐR:Fin r→Ambient n∂Measure.pi (fun _=>actualSpectralProbability f),
      ∃e∈actualSampleMarkerSet D R,
        0 < |e-t| ∧ |e-t|=actualSampleRadius D t R ∧ |e-t|≤markerDistance a c t∧
        ∀u∈actualSampleMarkerSet D R,|e-t|≤|u-t|:=by
  classical
  filter_upwards [actualSampleMarker_good_ae (r:=r) D hac ht f hf] with R hR
  let S:=((fun u:ℝ=>|u-t|) '' actualSampleMarkerSet D R)
  have hA:|a-t|∈S:=⟨a,mem_insert_self _ _,rfl⟩
  have hNE:S.Nonempty:=⟨_,hA⟩
  have hF:(actualSampleMarkerSet D R).Finite:=
    (Set.finite_iUnion (fun i=>(hR i).1)).insert c |>.insert a
  have hSF:S.Finite:=hF.image _
  let A:=hSF.toFinset
  have hAN:A.Nonempty:=⟨|a-t|,hSF.mem_toFinset.mpr hA⟩
  let m:=A.min' hAN
  have hm:m∈S:=hSF.mem_toFinset.mp (A.min'_mem hAN)
  have hMin:∀y∈S,m≤y:=fun y hy=>A.min'_le y (hSF.mem_toFinset.mpr hy)
  have hInf:sInf S=m:=le_antisymm (csInf_le ⟨m,hMin⟩ hm) (le_csInf hNE hMin)
  obtain ⟨e,he,hE⟩:=hm
  change |e-t|=m at hE
  have hrho:actualSampleRadius D t R=m:=(actualSampleRadius_eq_nearest D ht R).trans hInf
  have hne:e≠t:=by
    intro h
    rw [h] at he
    rcases he with ha|hc|hm
    · exact ht.1.ne ha.symm
    · exact ht.2.ne hc
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hm
      exact (hR i).2 hi
  refine ⟨e,he,abs_pos.mpr (sub_ne_zero.mpr hne),hE.trans hrho.symm,?_ ,?_⟩
  · rw [hE,←hrho]
    exact (actualSampleRadius_bounds D ht R).2.1
  · intro u hu
    rw [hE]
    exact hMin _ ⟨u,hu,rfl⟩

end
end R604
