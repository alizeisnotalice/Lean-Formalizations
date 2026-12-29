module
public import R532.ActualSPBinaryCode
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spNode_parent_image (M:ℕ)(S:Finset ℕ)(k:ℕ):
    (wwNodeSet M S k).image (fun i=>i/M)=wwNodeSet M S (k+1):=by
  unfold wwNodeSet
  rw [Finset.image_image]
  congr 1
  funext i
  exact (wwNode_parent_eq M k i).symm

theorem spProfile_count_step {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}(hP:spProfile T N S b e)
    {k:ℕ}(hk:k<N):
    (wwNodeSet (2^T) S k).card=(wwNodeSet (2^T) S (k+1)).card*2^(b k):=by
  rw [Finset.card_eq_sum_card_image (fun i:ℕ=>i/2^T),spNode_parent_image]
  exact Finset.sum_const_nat (fun p hp=>((hP k hk).2.2 p hp).2.2.1)

theorem spProfile_count {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}(hP:spProfile T N S b e):
    ∀l≤N,S.card=(wwNodeSet (2^T) S l).card*2^(∑k∈Finset.range l,b k):=by
  intro l
  induction l with
  |zero=>simp [wwNodeSet_zero]
  |succ l ih=>
    intro hl
    rw [ih (by omega),spProfile_count_step hP (by omega),Finset.sum_range_succ,pow_add]
    ring

theorem spProfile_root {T N:ℕ}{S:Finset ℕ}(hS:S.Nonempty)(hBox:S⊆Finset.range ((2^T)^N)):
    wwNodeSet (2^T) S N={0}:=by
  ext q
  constructor
  · intro hq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_singleton.mpr (Nat.div_eq_of_lt (Finset.mem_range.mp (hBox hi)))
  · intro hq
    obtain ⟨i,hi⟩:=hS
    exact Finset.mem_image.mpr ⟨i,hi,by rw [Finset.mem_singleton.mp hq];exact Nat.div_eq_of_lt (Finset.mem_range.mp (hBox hi))⟩

theorem spProfile_exact_count {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hBox:S⊆Finset.range ((2^T)^N))(hP:spProfile T N S b e):
    S.card=2^(∑k∈Finset.range N,b k):=by
  rw [spProfile_count hP N le_rfl,spProfile_root hS hBox,Finset.card_singleton,one_mul]

theorem spProfile_branch_cap {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hP:spProfile T N S b e):
    ∀k<N,b k≤ T-e k:=by
  intro k hk
  obtain ⟨p,hp⟩:=hS.image (fun i=>i/(2^T)^(k+1))
  have H:=(hP k hk).2.2 p hp
  have hcap:2^(b k)≤2^(T-e k):=by rw [←H.2.2.1];exact H.2.2.2.1
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1<2)).1 hcap

theorem spBinaryCode_power {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hP:spProfile T N S b e)(hT:0<T):
    2^(∑k∈Finset.range N,(T-e k))≤ ((2^T) • S).card:=by
  have H:=spBinaryCode_actual hS hP hT
  rw [←Finset.prod_range (n:=N) (fun k:ℕ=>2^(T-e k)),Finset.prod_pow_eq_pow_sum] at H
  exact H

end
end R532
