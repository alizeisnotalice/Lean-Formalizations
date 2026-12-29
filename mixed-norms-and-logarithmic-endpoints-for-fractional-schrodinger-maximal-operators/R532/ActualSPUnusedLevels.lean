module
public import R532.ActualSPGreedyGeometry
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spAncestorNC (T N C E:ℕ)(A:Finset ℕ):Prop:=
  ∀k≤ N,E≤ N-k→ ∀p∈wwNodeSet (2^T) A k,
    (A.filter (fun i=>i/(2^T)^k=p)).card*2^(C*(N-k))≤ A.card

theorem spWeightSum_zero_range (b:ℕ→ℕ)(N:ℕ):
    spWeightSum b 0 N=∑k∈Finset.range N,b k:=by
  unfold spWeightSum
  congr 1
  ext k;simp

/-- Nonconcentration of the actual original grid rules out a long
unconsumed coarse segment of the genuine greedy block construction. -/
theorem spGreedy_unused_actual {T N K B C₀ E L Q₀:ℕ}{A S:Finset ℕ}{b e:ℕ→ℕ}
    (hA:A.Nonempty)(hS:S.Nonempty)(hSA:S⊆A)(hBox:A⊆Finset.range ((2^T)^N))
    (hP:spProfile T N S b e)(hMass:A.card≤ 2^(L*N)*S.card)
    (hNC:spAncestorNC T N C₀ E A)(hL:0<L)(hQ:Q₀*L+B≤ C₀)(hE:Q₀*E≤ N):
    let t:=(spGoodLevels N K e).card
    let w:=spGoodWeight N K b e
    let a:=spGreedyPos w B t t
    Q₀*(t-a)≤ N∧spWeightSum b (spGoodEnum N K e a) N≤ B*(t-a):=by
  let t:=(spGoodLevels N K e).card
  let w:=spGoodWeight N K b e
  let a:=spGreedyPos w B t t
  let top:=spGoodEnum N K e a
  let U:=spWeightSum b top N
  have ha:a≤t:=spGreedyPos_le w B t t
  have htop:top≤ N:=spGoodEnum_le N K e a
  have hEnd:=spGoodEnum_end N K e
  have hUnused:U≤ B*(t-a):=by
    have H:=spGreedy_tail w B t
    rw [spGoodWeight_sum (N:=N) (K:=K) (b:=b) (e:=e) (a:=a) (d:=t) ha le_rfl,show spGoodEnum N K e t=N from hEnd] at H
    exact H
  have hGap:t-a≤ N-top:=by
    have H:=spGoodEnum_gap (N:=N) (K:=K) (e:=e) (a:=a) (b:=t) ha le_rfl
    rw [show spGoodEnum N K e t=N from hEnd] at H
    exact H
  change Q₀*(t-a)≤ N∧U≤ B*(t-a)
  refine ⟨?_,hUnused⟩
  by_cases hSmall:N-top<E
  · exact (Nat.mul_le_mul_left Q₀ (hGap.trans hSmall.le)).trans hE
  · obtain ⟨p,hp⟩:=hS.image (fun i=>i/(2^T)^top)
    have hpS:p∈wwNodeSet (2^T) S top:=hp
    have hpA:p∈wwNodeSet (2^T) A top:=Finset.image_subset_image hSA hp
    have hSub:(S.filter (fun i=>i/(2^T)^top=p))⊆A.filter (fun i=>i/(2^T)^top=p):=
      fun i hi=>Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    have hLoc:=hNC top htop (by omega) p hpA
    have H1: (S.filter (fun i=>i/(2^T)^top=p)).card*2^(C₀*(N-top))≤ A.card:=
      (Nat.mul_le_mul_right _ (Finset.card_le_card hSub)).trans hLoc
    have hBott:=spProfile_leaf_count hP top htop p hpS
    rw [←spWeightSum_zero_range] at hBott
    rw [hBott,←pow_add] at H1
    have hCount:=spProfile_exact_count hS (hSA.trans hBox) hP
    rw [←spWeightSum_zero_range,←spWeightSum_split b (a:=0) (b:=top) (c:=N) (Nat.zero_le _) htop] at hCount
    have H2:2^(spWeightSum b 0 top+C₀*(N-top))≤ 2^(L*N+spWeightSum b 0 top+U):=by
      apply H1.trans
      rw [hCount,←pow_add,←Nat.add_assoc] at hMass
      exact hMass
    have hEx:spWeightSum b 0 top+C₀*(N-top)≤ L*N+spWeightSum b 0 top+U:=
      (Nat.pow_le_pow_iff_right (by norm_num:1<2)).1 H2
    have hMul:=Nat.mul_le_mul_left C₀ hGap
    have hTop:C₀*(N-top)≤ L*N+B*(t-a):=by omega
    have H:=Nat.mul_le_mul_right (t-a) hQ
    rw [Nat.add_mul] at H
    have hFinal:Q₀*L*(t-a)≤ L*N:=by omega
    apply Nat.le_of_mul_le_mul_right (c:=L) _ hL
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hFinal

end
end R532
