module
public import R532.ActualWWTranslateAveraging

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section

def wwBlockBad {G:Type*} [DecidableEq G] (K:Finset (Finset G)) (a:ℝ) (U:Finset G):
    Finset G :=
  (K.filter (fun Q=>a < ((U∩Q).card:ℝ))).biUnion id

theorem wwBlockBad_mem {G:Type*} [DecidableEq G] {K:Finset (Finset G)}{a:ℝ}{U Q:Finset G}{z:G}
    (hQ:Q∈K)(h: a < ((U∩Q).card:ℝ))(hz:z∈Q): z∈wwBlockBad K a U :=
  Finset.mem_biUnion.mpr ⟨Q,Finset.mem_filter.mpr ⟨hQ,h⟩,hz⟩

/-- Saturated cells are disjoint within one scale, so their total
occupied mass cannot exceed the total set U. -/
theorem wwBlock_occupancy {G:Type*} [DecidableEq G] (K:Finset (Finset G))(U:Finset G)
    (hK:(↑K:Set (Finset G)).PairwiseDisjoint id):
    (∑Q∈K,(U∩Q).card)≤ U.card:=by
  classical
  have hd:(↑K:Set (Finset G)).PairwiseDisjoint (fun Q=>U∩Q):=by
    intro A hA B hB hAB
    exact (hK hA hB hAB).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  rw [←Finset.card_biUnion hd]
  exact Finset.card_le_card (by
    intro z hz
    obtain ⟨Q,hQ,hzQ⟩:=Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hzQ).1)

theorem wwBlockBad_card {G:Type*} [DecidableEq G] (K:Finset (Finset G))(U:Finset G)
    (hK:(↑K:Set (Finset G)).PairwiseDisjoint id)
    {a b:ℝ}(ha:0 < a)(hb:0 ≤ b)
    (hSize:∀Q∈K,(Q.card:ℝ)≤ b):
    ((wwBlockBad K a U).card:ℝ) ≤ (U.card:ℝ)*b/a:=by
  classical
  let H:=K.filter (fun Q=>a < ((U∩Q).card:ℝ))
  have hH:H⊆K:=Finset.filter_subset _ _
  have hSum:(H.card:ℝ)*a ≤ U.card:=by
    calc
      _=∑Q∈H,a:=by simp
      _≤∑Q∈H,((U∩Q).card:ℝ):=Finset.sum_le_sum (fun Q hQ=>(Finset.mem_filter.mp hQ).2.le)
      _≤_:=by exact_mod_cast wwBlock_occupancy H U (fun A hA B hB hAB=>hK (hH hA) (hH hB) hAB)
  have hCount:((wwBlockBad K a U).card:ℝ)≤(H.card:ℝ)*b:=by
    calc
      _≤∑Q∈H,(Q.card:ℝ):=by
        rw [←Nat.cast_sum]
        exact_mod_cast (Finset.card_biUnion_le (s:=H) (t:=id))
      _≤∑Q∈H,b:=Finset.sum_le_sum (fun Q hQ=>hSize Q (hH hQ))
      _=_:=by simp
  have hDiv: (H.card:ℝ)≤U.card/a:=(le_div_iff₀ ha).2 hSum
  exact hCount.trans ((mul_le_mul_of_nonneg_right hDiv hb).trans_eq (by ring))

def wwAllBad {G J:Type*} [DecidableEq G] (I:Finset J)(K:J→Finset (Finset G))
    (a:J→ℝ)(U:Finset G):Finset G :=
  U∪(I.biUnion (fun j=>wwBlockBad (K j) (a j) U))

/-- Upper bound on the actual bad set including both already occupied
points and saturated cells at every scale. -/
theorem wwAllBad_card {G J:Type*} [DecidableEq G] (I:Finset J)(K:J→Finset (Finset G))
    (a b:J→ℝ)(U:Finset G)
    (hK:∀j∈I,(↑(K j):Set (Finset G)).PairwiseDisjoint id)
    (ha:∀j∈I,0 < a j)(hb:∀j∈I,0 ≤ b j)(hSize:∀j∈I,∀Q∈K j,(Q.card:ℝ)≤ b j):
    ((wwAllBad I K a U).card:ℝ) ≤ (U.card:ℝ)*(1+∑j∈I,b j/a j):=by
  classical
  calc
    _≤(U.card:ℝ)+((I.biUnion (fun j=>wwBlockBad (K j) (a j) U)).card:ℝ):=by
      exact_mod_cast Finset.card_union_le U (I.biUnion (fun j=>wwBlockBad (K j) (a j) U))
    _≤(U.card:ℝ)+∑j∈I,((wwBlockBad (K j) (a j) U).card:ℝ):=by
      gcongr
      rw [←Nat.cast_sum]
      exact_mod_cast Finset.card_biUnion_le (s:=I) (t:=fun j=>wwBlockBad (K j) (a j) U)
    _≤(U.card:ℝ)+∑j∈I,(U.card:ℝ)*b j/a j:=
      add_le_add_right (Finset.sum_le_sum (fun j hj=>wwBlockBad_card (K j) U (hK j hj) (ha j hj) (hb j hj) (hSize j hj))) _
    _=_:=by rw [mul_add,mul_one,Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro j hj;ring

end
end R532
