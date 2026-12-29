module
public import R532.ActualRWRichRefinement

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwCoarseTubePointCount (P:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(t:ℤ×ℤ):ℕ:=
  (P.filter (fun p=>rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t))).card

theorem rwClosedCoarseIncidences_flip (P T:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ):
    rwClosedCoarseIncidences P T (fun _=>1) δ S=∑t∈T,(rwCoarseTubePointCount P δ S t:ℝ):=by
  unfold rwClosedCoarseIncidences rwClosedCoarseCount rwCoarseTubePointCount
  simp only [one_mul]
  simp_rw [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
  rw [Finset.sum_comm]

theorem rwCoarseTubePointCount_le (P:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(t:ℤ×ℤ)(I:ℕ)
    (hI:∀q∈P.image (rwParent S),(P.filter (fun p=>rwParent S p=q)).card≤I):
    rwCoarseTubePointCount P δ S t≤
      I*rwTubePointCount (P.image (rwParent S)) ((S:ℝ)*δ) (rwParent S t):=by
  let V:Finset (ℤ×ℤ):=(P.image (rwParent S)).filter
    (fun q=>rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) q (rwParent S t))
  let W:=P.filter (fun p=>rwClosedSixIncidence ((S:ℝ)*δ) ((S:ℝ)*δ) (rwParent S p) (rwParent S t))
  have hMap:(↑W:Set (ℤ×ℤ)).MapsTo (rwParent S) V:=by
    intro p hp
    obtain ⟨hpP,hpI⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,hpI⟩
  change W.card≤I*V.card
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  calc
    _≤∑q∈V,I:=Finset.sum_le_sum (fun q hq=>(Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hI q (Finset.mem_filter.mp hq).1))
    _=_:=by simp [mul_comm]

theorem rwCoarseIncidences_bound (P T:Finset (ℤ×ℤ))(δ:ℝ)(S:ℕ)(C:ℝ)
    (h:∀t∈T,(rwCoarseTubePointCount P δ S t:ℝ)≤C):
    rwClosedCoarseIncidences P T (fun _=>1) δ S≤C*T.card:=by
  rw [rwClosedCoarseIncidences_flip]
  exact (Finset.sum_le_sum h).trans_eq (by simp [nsmul_eq_mul,mul_comm])

end
end R532
