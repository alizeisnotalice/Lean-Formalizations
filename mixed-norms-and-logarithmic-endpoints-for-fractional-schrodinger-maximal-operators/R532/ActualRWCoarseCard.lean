module
public import R532.ActualRWTubeletTotals

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwParentFiber_card {S:ℕ}(hS:0<S)(P:Finset (ℤ×ℤ))(q:ℤ×ℤ):
    (P.filter (fun p=>rwParent S p=q)).card≤S^2:=by
  let F:=P.filter (fun p=>rwParent S p=q)
  let U:=Finset.Ico (0:ℤ) (S:ℤ) ×ˢ Finset.Ico (0:ℤ) (S:ℤ)
  have hCard:(F.image (rwTubeRemainder S)).card=F.card:=Finset.card_image_of_injOn
    (fun p hp r hr he=>rwTubeRemainder_inj (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2 he)
  have hSub:F.image (rwTubeRemainder S)⊆U:=by
    intro p hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨h₁,h₂,h₃,h₄⟩:=rwTubeRemainder_bounds hS r
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁,h₂⟩,Finset.mem_Ico.mpr ⟨h₃,h₄⟩⟩
  have H:=Finset.card_le_card hSub
  rw [hCard] at H
  have hU:U.card=S^2:=by
    unfold U
    rw [Finset.card_product,Int.card_Ico]
    simp [sq]
  exact H.trans_eq hU

theorem rwParentImage_card {S:ℕ}(hS:0<S)(P:Finset (ℤ×ℤ)):
    P.card≤S^2*(P.image (rwParent S)).card:=by
  rw [Finset.card_eq_sum_card_image (rwParent S) P]
  exact (Finset.sum_le_sum (fun q hq=>rwParentFiber_card hS P q)).trans_eq (by simp [mul_comm])

theorem rwTubelet_coarse_tail_card {S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ))(N:ℤ×ℤ→ℕ)(k:ℕ):
    (T.filter (fun t=>k≤N (rwParent S t))).card≤
      S^2*((T.image (rwParent S)).filter (fun t=>k≤N t)).card:=by
  let F:=T.filter (fun t=>k≤N (rwParent S t))
  have hSub:F.image (rwParent S)⊆(T.image (rwParent S)).filter (fun t=>k≤N t):=by
    intro t ht
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  exact (rwParentImage_card hS F).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hSub))

theorem rwTubelet_coarse_tail_sum {S:ℕ}(hS:0<S)(T:Finset (ℤ×ℤ))(N:ℤ×ℤ→ℕ)
    {a:ℕ}(ha:0<a){C:ℝ}(hC:0≤C)
    (hTail:∀k:ℕ,a≤k→(((T.image (rwParent S)).filter (fun t=>k≤N t)).card:ℝ)≤C/(k:ℝ)^3):
    (∑t∈T,(N (rwParent S t):ℝ))≤(a:ℝ)*T.card+4*((S:ℝ)^2*C)/(a:ℝ)^2:=by
  apply rwRich_tail_sum T (fun t=>N (rwParent S t)) ha (by positivity)
  intro k hk
  have H:=rwTubelet_coarse_tail_card hS T N k
  have hR:((T.filter (fun t=>k≤N (rwParent S t))).card:ℝ)≤(S:ℝ)^2*((T.image (rwParent S)).filter (fun t=>k≤N t)).card:=by exact_mod_cast H
  exact hR.trans ((mul_le_mul_of_nonneg_left (hTail k hk) (sq_nonneg _)).trans_eq (by ring))

end
end R532
