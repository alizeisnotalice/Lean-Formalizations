module
public import R532.ActualSPDifferenceMass
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spDiffSizes (C:Finset ℝ):Finset ℝ:=(C ×ˢ C).image (fun z=>|z.1-z.2|)

theorem spDiffMass_mono (C:Finset ℝ){r s:ℝ}(hrs:r≤ s):spDiffMass C 0 r≤ spDiffMass C 0 s:=by
  unfold spDiffMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (show spDiffPairs C 0 r⊆spDiffPairs C 0 s from fun z hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.trans hrs⟩))

theorem spDiffSizes_zero {C:Finset ℝ}(hC:C.Nonempty):0∈spDiffSizes C:=by
  obtain ⟨c,hc⟩:=hC
  exact Finset.mem_image.mpr ⟨(c,c),Finset.mem_product.mpr ⟨hc,hc⟩,by simp⟩

theorem spDiffSizes_le {C:Finset ℝ}(hC:∀ c∈C,c∈Icc (0:ℝ) 1):
    ∀ r∈spDiffSizes C,0≤ r∧r≤1:=by
  intro r hr
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hr
  obtain ⟨hx,hy⟩:=Finset.mem_product.mp hz
  have h1:=hC z.1 hx
  have h2:=hC z.2 hy
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [h1.1,h2.2],by linarith only [h1.2,h2.1]⟩⟩

theorem spDiffMass_full {C:Finset ℝ}(hC:C.Nonempty){r:ℝ}
    (hr:∀ u∈spDiffSizes C,u≤ r):spDiffMass C 0 r=1:=by
  have he:spDiffPairs C 0 r=C ×ˢ C:=by
    ext z
    simp only [spDiffPairs,Finset.mem_filter,sub_zero,Finset.mem_product]
    exact ⟨And.left,fun h=>⟨h,hr _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr h))⟩⟩
  unfold spDiffMass
  rw [he,Finset.card_product,Nat.cast_mul,←pow_two,div_self]
  exact pow_ne_zero _ (by exact_mod_cast hC.card_ne_zero)

theorem spDiffMass_at_max {C:Finset ℝ}(hC:C.Nonempty){r:ℝ}(hr:0≤ r):
    ∃u∈spDiffSizes C,u≤ r∧spDiffMass C 0 u=spDiffMass C 0 r:=by
  let U:Finset ℝ:=(spDiffSizes C).filter (fun x=>x≤ r)
  have hU:U.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨spDiffSizes_zero hC,hr⟩⟩
  let u:=U.max' hU
  have hu: u∈U:=Finset.max'_mem _ _
  refine ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2,?_⟩
  have he:spDiffPairs C 0 u=spDiffPairs C 0 r:=by
    ext z
    simp only [spDiffPairs,Finset.mem_filter,sub_zero]
    constructor
    · exact fun h=>⟨h.1,h.2.trans (Finset.mem_filter.mp hu).2⟩
    · intro h
      refine ⟨h.1,?_⟩
      exact Finset.le_max' U _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h.1,h.2⟩)
  simp [spDiffMass,he]

/-- Finite minimum crossing of the actual autocorrelation exponent. -/
theorem spDiffMass_choose_scale {C:Finset ℝ}(hC:C.Nonempty)
    (hBox:∀ c∈C,c∈Icc (0:ℝ) 1){δ b τ:ℝ}(hδ:0<δ)(hδOne:δ<1)(hδb:δ≤ b)(hτ:0<τ)
    (hSmall:∀r∈Icc δ b,spDiffMass C 0 r<r^τ):
    ∃v:ℝ,b<v∧v≤1∧v∈spDiffSizes C∧v^τ≤ spDiffMass C 0 v∧
      (∀r∈Ico δ v,spDiffMass C 0 r<r^τ):=by
  let J:Finset ℝ:=(spDiffSizes C).filter (fun r=>δ<r∧r^τ ≤ spDiffMass C 0 r)
  let R:ℝ:=(spDiffSizes C).max' ⟨0,spDiffSizes_zero hC⟩
  have hR:R∈spDiffSizes C:=Finset.max'_mem _ _
  have hR01:=spDiffSizes_le hBox R hR
  have hFull:=spDiffMass_full hC (r:=R) (fun u hu=>Finset.le_max' _ _ hu)
  have hδlt:δ<R:=by
    by_contra! h
    have hm:=spDiffMass_mono C h
    have hl:=hSmall δ ⟨le_rfl,hδb⟩
    have hδ1:δ^τ≤1:=Real.rpow_le_one (le_of_lt hδ) hδOne.le hτ.le
    linarith only [hm,hl,hFull,hδ1]
  have hJ:J.Nonempty:=⟨R,Finset.mem_filter.mpr ⟨hR,hδlt,by rw [hFull];exact Real.rpow_le_one hR01.1 hR01.2 hτ.le⟩⟩
  let v:=J.min' hJ
  have hv:v∈J:=Finset.min'_mem _ _
  obtain ⟨hvSize,hvδ,hvMass⟩:=Finset.mem_filter.mp hv
  have hvB:b<v:=by
    by_contra! h
    exact (not_lt_of_ge hvMass) (hSmall v ⟨hvδ.le,h⟩)
  refine ⟨v,hvB,(spDiffSizes_le hBox v hvSize).2,hvSize,hvMass,?_⟩
  intro r hr
  obtain ⟨u,hu,hur,hM⟩:=spDiffMass_at_max hC (hδ.le.trans hr.1)
  by_cases huδ:u≤ δ
  · exact (show spDiffMass C 0 r<r^τ by
      have H:=spDiffMass_mono C huδ
      have hl:=hSmall δ ⟨le_rfl,hδb⟩
      have hp:=Real.rpow_le_rpow hδ.le hr.1 hτ.le
      rw [hM] at H
      linarith only [H,hl,hp])
  · by_contra! h
    have hPow:=Real.rpow_le_rpow (spDiffSizes_le hBox u hu).1 hur hτ.le
    have huJ:u∈J:=Finset.mem_filter.mpr ⟨hu,lt_of_not_ge huδ,(hPow.trans h).trans_eq hM.symm⟩
    exact (not_le_of_gt (hur.trans_lt hr.2)) (Finset.min'_le _ _ huJ)

end
end R532
