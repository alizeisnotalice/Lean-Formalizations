module
public import R604.ActualSturmRootRank
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace R604
open Set Polynomial Finset
noncomputable section

def actualRootByRank (p:Polynomial ℝ)(i:Fin p.roots.toFinset.card):ℝ:=
  p.roots.toFinset.orderEmbOfFin rfl i

theorem actualRootByRank_mem (p:Polynomial ℝ)(i:Fin p.roots.toFinset.card):
    actualRootByRank p i∈p.roots.toFinset:=
  Finset.orderEmbOfFin_mem _ rfl i

theorem actualRootByRank_rank (p:Polynomial ℝ)(i:Fin p.roots.toFinset.card):
    lowerRootRank p (actualRootByRank p i)=i:=by
  classical
  let f:=p.roots.toFinset.orderEmbOfFin rfl
  have hmap:Finset.univ.map f.toEmbedding=p.roots.toFinset:=
    Finset.map_orderEmbOfFin_univ _ rfl
  unfold lowerRootRank actualRootByRank
  change (p.roots.toFinset.filter (·<f i)).card=i
  rw [←congrArg (fun S:Finset ℝ=> (S.filter (·<f i)).card) hmap]
  rw [Finset.filter_map,Finset.card_map]
  have hflt:(Finset.univ.filter ((·<f i) ∘ f.toEmbedding))=Finset.Iio i:=by
    ext j
    simp [Function.comp_def]
  rw [hflt,Fin.card_Iio]

theorem actualSturmRootIndex_iff (p:Polynomial ℝ)(k:ℕ):
    (∃t∈p.roots.toFinset,sturmBooleanCount p (rootRankQueries t)=2*(k:ℤ))↔
      k<p.roots.toFinset.card:=by
  classical
  constructor
  · rintro ⟨t,ht,h⟩
    rw [sturmRootRank_exact] at h
    have he:lowerRootRank p t=k:=by omega
    rw [←he]
    unfold lowerRootRank
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro hEq
    rw [←hEq] at ht
    exact lt_irrefl t (Finset.mem_filter.mp ht).2
  · intro hk
    refine ⟨actualRootByRank p ⟨k,hk⟩,actualRootByRank_mem _ _,?_⟩
    rw [sturmRootRank_exact,actualRootByRank_rank]

theorem actualSturmRootIndex_exists_unique (p:Polynomial ℝ)(k:ℕ)
    (hk:k<p.roots.toFinset.card):
    ∃!t:ℝ,t∈p.roots.toFinset∧sturmBooleanCount p (rootRankQueries t)=2*(k:ℤ):=by
  obtain ⟨t,ht,hr⟩:=(actualSturmRootIndex_iff p k).2 hk
  exact ⟨t,⟨ht,hr⟩,fun s hs=>actual_sturm_root_rank_graph p k s t hs.1 ht hs.2 hr⟩

end
end R604
