module
public import R532.ActualSPNatPR
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spNat_nsmul_subset {A B:Finset ℕ}(h:A⊆B)(m:ℕ):m • A⊆m • B:=by
  induction m with
  |zero=>simp
  |succ m ih=>
    rw [succ_nsmul,succ_nsmul]
    exact Finset.add_subset_add ih h

/-- Exact profile-saturation inequality obtained from the actual
binary sum injections and the actual integer PR theorem. -/
theorem spProfile_saturation {T N D L:ℕ}{A S:Finset ℕ}{b e:ℕ→ℕ}
    (hT:0<T)(hA:A.Nonempty)(hS:S.Nonempty)(hSA:S⊆A)
    (hBox:S⊆Finset.range ((2^T)^N))(hP:spProfile T N S b e)
    (hD:(A+A).card≤ 2^D*A.card)(hMass:A.card≤ 2^(L*N)*S.card):
    (∑k∈Finset.range N,(T-e k))≤ D*2^T+L*N+∑k∈Finset.range N,b k:=by
  have hCode:=spBinaryCode_power hS hP hT
  have hPR:=spNatPR_actual hA hD (2^T)
  have hSub:((2^T) • S).card≤((2^T) • A).card:=Finset.card_le_card (spNat_nsmul_subset hSA _)
  have hC:=spProfile_exact_count hS hBox hP
  have H:2^(∑k∈Finset.range N,(T-e k))≤ 2^(D*2^T+L*N+∑k∈Finset.range N,b k):=by
    apply hCode.trans
    apply hSub.trans
    apply hPR.trans
    calc
      _≤ 2^(D*2^T)*(2^(L*N)*S.card):=Nat.mul_le_mul_left _ hMass
      _=_:=by rw [hC,pow_add,pow_add];ring
  exact (Nat.pow_le_pow_iff_right (by norm_num:1<2)).1 H

def spGoodLevels (N K:ℕ)(e:ℕ→ℕ):Finset ℕ:=(Finset.range N).filter (fun k=>K≤e k)

theorem spGoodLevels_count (T N K:ℕ)(e:ℕ→ℕ):
    (T-K)*(N-(spGoodLevels N K e).card)≤ ∑k∈Finset.range N,(T-e k):=by
  let J:Finset ℕ:=(Finset.range N).filter (fun k=>e k<K)
  have hJ:J.card=N-(spGoodLevels N K e).card:=by
    have h:=Finset.card_filter_add_card_filter_not (s:=Finset.range N) (p:=fun k=>K≤e k)
    have hEq:(Finset.range N).filter (fun k=>¬K≤e k)=J:=by ext k;simp [J,not_le]
    rw [hEq,Finset.card_range] at h
    change (spGoodLevels N K e).card+J.card=N at h
    omega
  rw [←hJ]
  calc
    _=∑_k∈J,(T-K):=by simp [Nat.mul_comm]
    _≤ ∑k∈J,(T-e k):=Finset.sum_le_sum (fun k hk=>Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_filter.mp hk).2) _)
    _≤ _:=Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A genuine regular tree, retaining a polynomial-per-block
fraction of the original integer grid, with an explicit lower bound
on the number of highly separated levels. -/
theorem spPorousLevels_actual {T N D H L K:ℕ}{A:Finset ℕ}
    (hT:0<T)(hA:A.Nonempty)(hBox:A⊆Finset.range ((2^T)^N))
    (hD:(A+A).card≤ 2^D*A.card)(hSize:A.card≤ 2^H)
    (hL:spBranchLoss T≤ 2^L):
    ∃S⊆A,∃b e:ℕ→ℕ,spProfile T N S b e∧S.Nonempty∧A.card≤ 2^(L*N)*S.card∧
      (∑k∈Finset.range N,b k)≤ H∧
      (T-K)*(N-(spGoodLevels N K e).card)≤ H+D*2^T+L*N:=by
  obtain ⟨S,hSA,hReg,hLoss⟩:=spUniformTree_actual T N A
  have hS:S.Nonempty:=Finset.card_pos.mp (by
    by_contra! h
    have hz:S.card=0:=by omega
    rw [hz,mul_zero] at hLoss
    have H:=hA.card_pos
    omega)
  obtain ⟨b,e,hP⟩:=spProfile_exists hReg
  have hM:A.card≤ 2^(L*N)*S.card:=by
    apply hLoss.trans
    rw [pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL _)
  have hBoxS:=hSA.trans hBox
  have hCount:=spProfile_exact_count hS hBoxS hP
  have hB:(∑k∈Finset.range N,b k)≤ H:= by
    have H':S.card≤ 2^H:=(Finset.card_le_card hSA).trans hSize
    rw [hCount] at H'
    exact (Nat.pow_le_pow_iff_right (by norm_num:1<2)).1 H'
  have hSat:=spProfile_saturation hT hA hS hSA hBoxS hP hD hM
  refine ⟨S,hSA,b,e,hP,hS,hM,hB,?_⟩
  exact (spGoodLevels_count T N K e).trans (hSat.trans (by omega))

end
end R532
