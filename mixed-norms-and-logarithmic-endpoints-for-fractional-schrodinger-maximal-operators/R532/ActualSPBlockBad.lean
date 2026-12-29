module
public import R532.ActualSPProjectionOverlap
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spBlockIndices (M g:ℕ):Finset ℕ:=Finset.Ico (g*M) ((g+1)*M)
def spBlockPair (M:ℕ)(p:ℕ × ℕ):Finset (ℕ × ℕ):=
  spBlockIndices M (p.1/M) ×ˢ spBlockIndices M (p.2/M)

def spBlockBad (M:ℕ)(c:ℝ)(A B:ℕ→Finset ℕ)(p:ℕ × ℕ):Prop:=
  ∃q∈spBlockPair M p,q≠p∧¬Disjoint
    (spProjectedCells c (A p.1) (B p.2)) (spProjectedCells c (A q.1) (B q.2))

theorem spBlockIndices_card (M g:ℕ):(spBlockIndices M g).card=M:=by
  unfold spBlockIndices
  rw [Nat.card_Ico,Nat.add_mul,one_mul]
  omega

theorem spBlockIndices_mem {M i g:ℕ}(hM:0<M):
    i∈spBlockIndices M g↔i/M=g:=by
  unfold spBlockIndices
  rw [Finset.mem_Ico,←Nat.le_div_iff_mul_le hM,←Nat.div_lt_iff_lt_mul hM]
  omega

theorem spBlockIndices_subrange {M R g:ℕ}(hg:g<R):spBlockIndices M g⊆Finset.range (R*M):=by
  intro i hi
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right M (by omega)))

theorem spBlockPair_card (M:ℕ)(p:ℕ × ℕ):(spBlockPair M p).card=M^2:=by
  simp [spBlockPair,Finset.card_product,spBlockIndices_card,pow_two]

theorem spCenter_abs_gap {G:ℝ}(a:ℕ→ℝ)(n:ℕ)(hC:∀i<n,∀j<n,i<j→a i+G≤ a j)
    {i j:ℕ}(hi:i<n)(hj:j<n)(hne:i≠j):
    G≤ |a i-a j|:=by
  rcases lt_or_gt_of_ne hne with h|h
  · have H:=hC i hi j hj h
    linarith only [H,neg_le_abs (a i-a j)]
  · have H:=hC j hj i hi h
    linarith only [H,le_abs_self (a i-a j)]

/-- True per-child-pair union bound over at most M² competing pairs
in the same block, on the actual normalized difference law. -/
theorem spBlockBad_count {C:Finset ℝ}{v δ τ D G:ℝ}
    (hC:(spPosPairs C v).Nonempty)(hv:0<v)(hD:0≤ D)(hG:4*D+1<G)
    (hSlope:∀a r:ℝ,δ≤r*v→ r<1→ spSlopeFrac C v a r≤ 14*r^τ)
    (A B:ℕ→Finset ℕ)(a b:ℕ→ℝ)(M R:ℕ)(hM:0<M)(p:ℕ × ℕ)
    (hp1:p.1<R*M)(hp2:p.2<R*M)
    (hAc:∀i<R*M,∀j<R*M,i<j→a i+G≤ a j)
    (hBc:∀i<R*M,∀j<R*M,i<j→b i+G≤ b j)
    (hA:∀i<R*M,∀x∈A i,|(x:ℝ)-a i|≤ D)
    (hB:∀i<R*M,∀x∈B i,|(x:ℝ)-b i|≤ D)
    (hScale:δ≤((4*D+1)/G)*v):
    (((spPosPairs C v).filter (fun u=>spBlockBad M (spNormSlope v u) A B p)).card:ℝ)≤
      (M:ℝ)^2*(14*((4*D+1)/G)^τ*((spPosPairs C v).card:ℝ)):=by
  have hGPos:0<G:=by linarith
  let P:=spPosPairs C v
  let I:Finset (ℕ × ℕ):=(spBlockPair M p).erase p
  let E(q:ℕ × ℕ):Finset (ℝ × ℝ):=P.filter (fun u=>¬Disjoint
    (spProjectedCells (spNormSlope v u) (A p.1) (B p.2))
    (spProjectedCells (spNormSlope v u) (A q.1) (B q.2)))
  have hSub:P.filter (fun u=>spBlockBad M (spNormSlope v u) A B p)⊆I.biUnion E:=by
    intro u hu
    obtain ⟨huP,q,hq,hne,hColl⟩:=Finset.mem_filter.mp hu
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_erase.mpr ⟨hne,hq⟩,Finset.mem_filter.mpr ⟨huP,hColl⟩⟩
  have hpG1:p.1/M<R:=(Nat.div_lt_iff_lt_mul hM).2 hp1
  have hpG2:p.2/M<R:=(Nat.div_lt_iff_lt_mul hM).2 hp2
  have hEach(q:ℕ × ℕ)(hq:q∈I):(E q).card≤ 14*((4*D+1)/G)^τ*(P.card:ℝ):=by
    obtain ⟨hne,hqB⟩:=Finset.mem_erase.mp hq
    obtain ⟨hq1',hq2'⟩:=Finset.mem_product.mp hqB
    have hq1:q.1<R*M:=Finset.mem_range.mp (spBlockIndices_subrange hpG1 hq1')
    have hq2:q.2<R*M:=Finset.mem_range.mp (spBlockIndices_subrange hpG2 hq2')
    have hSep:G≤ |b p.2-b q.2|∨(b p.2=b q.2∧G≤ |a p.1-a q.1|):=by
      by_cases h:p.2=q.2
      · refine Or.inr ⟨congrArg b h,spCenter_abs_gap a (R*M) hAc hp1 hq1 ?_⟩
        intro h1;exact hne (Prod.ext h1.symm h.symm)
      · exact Or.inl (spCenter_abs_gap b (R*M) hBc hp2 hq2 h)
    exact spProjected_pair_collision_fraction hC hv hD hG hSlope (hA p.1 hp1) (hA q.1 hq1)
      (hB p.2 hp2) (hB q.2 hq2) hSep hScale
  have hCount:(I.card:ℝ)≤(M:ℝ)^2:=by exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (spBlockPair_card M p)
  have hUnion:((P.filter (fun u=>spBlockBad M (spNormSlope v u) A B p)).card:ℝ)≤ ∑q∈I,((E q).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  apply hUnion.trans
  calc
    _≤ ∑_q∈I,14*((4*D+1)/G)^τ*(P.card:ℝ):=Finset.sum_le_sum hEach
    _=(I.card:ℝ)*(14*((4*D+1)/G)^τ*(P.card:ℝ)):=by simp
    _≤ _:=mul_le_mul_of_nonneg_right hCount (by positivity)

end
end R532
