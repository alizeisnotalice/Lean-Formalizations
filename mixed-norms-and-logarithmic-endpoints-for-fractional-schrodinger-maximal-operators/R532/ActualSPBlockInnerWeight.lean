module
public import R532.ActualSPBlockBad
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spBlockUnion (M g:ℕ)(A:ℕ→Finset ℕ):Finset ℕ:=(spBlockIndices M g).biUnion A

def spInnerWeight (M:ℕ)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):ℝ:=
  if spBlockBad M c A B p then (4*(M:ℝ))⁻¹ else 1

def spBlockWeight (M R:ℕ)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):ℝ:=
  (4*(R:ℝ))⁻¹*spInnerWeight M c A B p

theorem spInnerWeight_range {M:ℕ}(hM:0<M)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):
    0≤ spInnerWeight M c A B p∧spInnerWeight M c A B p≤ 1:=by
  have H:(1:ℝ)≤ M:=by exact_mod_cast hM
  unfold spInnerWeight
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [H])⟩
  · norm_num

theorem spBlockWeight_nonneg (M R:ℕ)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):
    0≤ spBlockWeight M R c A B p:=by
  unfold spBlockWeight spInnerWeight
  split <;> positivity

theorem spBlockIndices_order {M g h i j:ℕ}(hgh:g<h)
    (hi:i∈spBlockIndices M g)(hj:j∈spBlockIndices M h):
    i<j:=by
  exact ((Finset.mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right M (by omega))).trans_le (Finset.mem_Ico.mp hj).1

theorem spBlockUnion_order {M R:ℕ}{A:ℕ→Finset ℕ}
    (hA:∀i<R*M,∀j<R*M,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ)):
    ∀g<R,∀h<R,g<h→∀x∈spBlockUnion M g A,∀y∈spBlockUnion M h A,(x:ℝ)+1<(y:ℝ):=by
  intro g hg h hh hgh x hx y hy
  obtain ⟨i,hi,hxi⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hyj⟩:=Finset.mem_biUnion.mp hy
  exact hA i (Finset.mem_range.mp (spBlockIndices_subrange hg hi)) j
    (Finset.mem_range.mp (spBlockIndices_subrange hh hj)) (spBlockIndices_order hgh hi hj) x hxi y hyj

theorem spProjectedCells_mono {c:ℝ}{A B U V:Finset ℕ}(hA:A⊆U)(hB:B⊆V):
    spProjectedCells c A B⊆spProjectedCells c U V:=by
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩:=spProjectedCells_witness hz
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hA hx,hB hy⟩,he⟩

/-- True within-block weighted overlap.  If two or more pairs
occupy the same cell, every one of those pairs is in the
actual bad collision event. -/
theorem spBlock_inner_sum {M R g h:ℕ}(hM:0<M)(hg:g<R)(hh:h<R){c:ℝ}(hc:0≤c)
    (A B:ℕ→Finset ℕ)(z:ℤ)
    (hA:∀i<R*M,∀j<R*M,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ))
    (hB:∀i<R*M,∀j<R*M,i<j→∀x∈B i,∀y∈B j,x≤ y):
    (∑p∈spProjectionActive c A B (spBlockIndices M g) (spBlockIndices M h) z,spInnerWeight M c A B p)≤ 1:=by
  let I:=spBlockIndices M g
  let J:=spBlockIndices M h
  let P:=spProjectionActive c A B I J z
  have hC:P.card≤ M+M+1:=by
    change (spProjectionActive c A B (Finset.Ico (g*M) ((g+1)*M)) (Finset.Ico (h*M) ((h+1)*M)) z).card≤ M+M+1
    rw [Nat.add_mul,one_mul,Nat.add_mul,one_mul]
    apply spProjectionActive_card hc A B (g*M) (h*M) M M z
    · intro i hi j hj hij x hx y hy
      have hi':i∈I:=by simpa [I,spBlockIndices,Nat.add_mul] using hi
      have hj':j∈I:=by simpa [I,spBlockIndices,Nat.add_mul] using hj
      exact hA i (Finset.mem_range.mp (spBlockIndices_subrange hg hi')) j (Finset.mem_range.mp (spBlockIndices_subrange hg hj')) hij x hx y hy
    · intro i hi j hj hij x hx y hy
      have hi':i∈J:=by simpa [J,spBlockIndices,Nat.add_mul] using hi
      have hj':j∈J:=by simpa [J,spBlockIndices,Nat.add_mul] using hj
      exact hB i (Finset.mem_range.mp (spBlockIndices_subrange hh hi')) j (Finset.mem_range.mp (spBlockIndices_subrange hh hj')) hij x hx y hy
  by_cases hFew:P.card≤ 1
  · calc
      _≤ ∑_p∈P,(1:ℝ):=Finset.sum_le_sum (fun p hp=>(spInnerWeight_range hM c A B p).2)
      _=(P.card:ℝ):=by simp
      _≤ _:=by exact_mod_cast hFew
  · have hBad:∀p∈P,spBlockBad M c A B p:=by
      intro p hp
      have hpP:=Finset.mem_filter.mp hp
      obtain ⟨hpI,hpJ⟩:=Finset.mem_product.mp hpP.1
      have hp1:p.1/M=g:=(spBlockIndices_mem hM).1 hpI
      have hp2:p.2/M=h:=(spBlockIndices_mem hM).1 hpJ
      have hOther:∃q∈P,q≠p:=by
        obtain ⟨q,hq,r,hr,hn⟩:=Finset.one_lt_card.mp (by omega:1<P.card)
        by_cases he:q=p
        · exact ⟨r,hr,he ▸ hn.symm⟩
        · exact ⟨q,hq,he⟩
      obtain ⟨q,hq,hne⟩:=hOther
      have hqP:=Finset.mem_filter.mp hq
      refine ⟨q,?_,hne,Finset.not_disjoint_iff.mpr ⟨z,hpP.2,hqP.2⟩⟩
      change q∈spBlockIndices M (p.1/M) ×ˢ spBlockIndices M (p.2/M)
      rw [hp1,hp2]
      exact hqP.1
    have hSum:∑p∈P,spInnerWeight M c A B p=(P.card:ℝ)*(4*(M:ℝ))⁻¹:=by
      unfold spInnerWeight
      rw [Finset.sum_congr rfl (fun p hp=>if_pos (hBad p hp))]
      simp
    change (∑p∈P,spInnerWeight M c A B p)≤ 1
    rw [hSum,←div_eq_mul_inv]
    have HM:(0:ℝ)<M:=by exact_mod_cast hM
    have H:(P.card:ℝ)≤(M:ℝ)+(M:ℝ)+1:=by exact_mod_cast hC
    have hM1:(1:ℝ)≤ M:=by exact_mod_cast hM
    exact (div_le_one (by positivity)).2 (by linarith only [H,hM1])

end
end R532
