module
public import R532.ActualRWNestedUniform

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwUniformAt_parent_card_ratio (P Q:Finset (ℤ×ℤ))(W:ℕ)
    (hQ:Q⊆P)(hU:rwUniformAt P W):
    Q.card*(P.image (rwParent W)).card≤P.card*(Q.image (rwParent W)).card:=by
  obtain ⟨b,hb,hB⟩:=hU
  have hP:P.card=(P.image (rwParent W)).card*b:=by
    rw [Finset.card_eq_sum_card_image (rwParent W) P]
    exact Finset.sum_const_nat hB
  have hQ':Q.card≤(Q.image (rwParent W)).card*b:=by
    rw [Finset.card_eq_sum_card_image (rwParent W) Q]
    calc
      _≤∑q∈Q.image (rwParent W),b:=Finset.sum_le_sum (fun q hq=>by
        rw [←hB q (Finset.image_subset_image hQ hq)]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hQ))
      _=_:=by simp
  rw [hP]
  exact (Nat.mul_le_mul_right _ hQ').trans_eq (by ring)

theorem rwUniformAt_transfer_richness {δ:ℝ}(P Q:Finset (ℤ×ℤ))(W:ℕ)
    (hQ:Q⊆P)(hF:Q.Nonempty)(hP:rwUniformAt P W)
    {K:ℝ}(hK:0≤ K)(hLoss:(P.card:ℝ)≤K*Q.card)
    (t:ℤ×ℤ){C:ℝ}(hC:0≤ C)
    (hTube:(( (P.image (rwParent W)).filter (fun q=>rwClosedSixIncidence δ δ q t)).card:ℝ)≤C*(P.image (rwParent W)).card):
    (((Q.image (rwParent W)).filter (fun q=>rwClosedSixIncidence δ δ q t)).card:ℝ)≤(K*C)*(Q.image (rwParent W)).card:=by
  have hPpos:0<(Q.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hF
  have H:=rwUniformAt_parent_card_ratio P Q W hQ hP
  have H':(Q.card:ℝ)*(P.image (rwParent W)).card≤(P.card:ℝ)*(Q.image (rwParent W)).card:=by exact_mod_cast H
  have hD:((P.image (rwParent W)).card:ℝ)≤K*(Q.image (rwParent W)).card:=by
    apply le_of_mul_le_mul_left _ hPpos
    exact H'.trans ((mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _)).trans_eq (by ring))
  have hU:(( (Q.image (rwParent W)).filter (fun q=>rwClosedSixIncidence δ δ q t)).card:ℝ)≤
      (( (P.image (rwParent W)).filter (fun q=>rwClosedSixIncidence δ δ q t)).card:ℝ):=by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image hQ))
  exact hU.trans (hTube.trans ((mul_le_mul_of_nonneg_left hD hC).trans_eq (by ring)))

theorem rwUniform_nested_incidence (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR:R.Nonempty)
    (W:ℕ→ℕ)(hW:∀j,0<W j)(h0:W 0=1)(hDiv:∀i j,i≤j→W i∣W j)(n:ℕ):
    ∃P⊆R.image Prod.fst,∃R'⊆R,R'.Nonempty∧R'=R.filter (fun x=>x.1∈P)∧R'.image Prod.fst=P∧
      R.card≤(2*(Nat.log 2 R.card+1))^(n+1)*R'.card ∧
      ∀j≤n,rwUniformAt P (W j):=by
  let P₀:=R.image Prod.fst
  let d(p:ℤ×ℤ):ℕ:=(R.filter (fun x=>x.1=p)).card
  let f(p:ℤ×ℤ):ℕ:=Nat.log 2 (d p)
  let I:=Finset.range (Nat.log 2 R.card+1)
  have hf:∀p∈P₀,f p∈I:=fun p hp=>Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_filter_le _ _)))
  let w(k:ℕ):ℕ:=∑p∈P₀.filter (fun p=>f p=k),d p
  have hSum:R.card=∑k∈I,w k:=by
    rw [Finset.card_eq_sum_card_image Prod.fst R]
    exact (Finset.sum_fiberwise_of_maps_to hf d).symm
  obtain ⟨k,hk,hMass⟩:=ww_weighted_pigeonhole I (Finset.nonempty_range_iff.mpr (by dsimp[I];omega)) w
  let P₁:=P₀.filter (fun p=>f p=k)
  let a:=2^k
  have ha:0<a:=by dsimp[a];positivity
  have hBounds:∀p∈P₁,a≤d p∧d p<2*a:=by
    intro p hp
    obtain ⟨hpP,hpk⟩:=Finset.mem_filter.mp hp
    have hD:0<d p:=by
      obtain ⟨x,hx,hxp⟩:=Finset.mem_image.mp hpP
      exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxp⟩⟩
    have h₁:=Nat.pow_log_le_self 2 hD.ne'
    have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (d p)
    change f p=k at hpk
    change 2^(f p)≤_ at h₁
    change _<2^(f p+1) at h₂
    rw [hpk] at h₁ h₂
    exact ⟨h₁,h₂.trans_le (by dsimp[a];rw [pow_succ,mul_comm])⟩
  obtain ⟨P,hP,hLoss,hU⟩:=rwUniform_nested P₁ W hW h0 hDiv n
  let R':=R.filter (fun x=>x.1∈P)
  have hPsub:P⊆P₀:=hP.trans (Finset.filter_subset _ _)
  have hPimg:R'.image Prod.fst=P:=by
    ext p
    constructor
    · intro h;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hx).2
    · intro hp;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (hPsub hp);exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hp⟩,he⟩
  have hD:R'.card=∑p∈P,d p:=by
    rw [Finset.card_eq_sum_card_image Prod.fst R',hPimg]
    apply Finset.sum_congr rfl
    intro p hp
    have he:R'.filter (fun x=>x.1=p)=R.filter (fun x=>x.1=p):=by
      ext x;simp only [R',Finset.mem_filter];exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hp⟩,h.2⟩⟩
    rw [he]
  have hD':a*P.card≤R'.card:=by
    rw [hD,mul_comm]
    exact (by simp : P.card*a=∑p∈P,a).le.trans (Finset.sum_le_sum (fun p hp=>(hBounds p (hP hp)).1))
  have hMass':R.card≤I.card*w k:=by rw [hSum];exact hMass.trans_eq (by simp)
  have hW':w k≤2*a*P₁.card:=by
    change (∑p∈P₁,d p)≤_
    exact (Finset.sum_le_sum (fun p hp=>(hBounds p hp).2.le)).trans_eq (by simp [mul_comm,mul_left_comm])
  have hL:2*(Nat.log 2 P₁.card+1)≤2*(Nat.log 2 R.card+1):=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right
      ((Finset.card_filter_le _ _).trans Finset.card_image_le)))
  have hLoss':P₁.card≤(2*(Nat.log 2 R.card+1))^n*P.card:=
    hLoss.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL _))
  have hOut:R.card≤(2*(Nat.log 2 R.card+1))^(n+1)*R'.card:=by
    have H:=hMass'.trans (Nat.mul_le_mul_left _ (hW'.trans (Nat.mul_le_mul_left _ hLoss')))
    dsimp[I] at H
    rw [Finset.card_range] at H
    have he:(Nat.log 2 R.card+1)*(2*a*((2*(Nat.log 2 R.card+1))^n*P.card))=
      (2*(Nat.log 2 R.card+1))^(n+1)*(a*P.card):=by rw [pow_succ];ring
    rw [he] at H
    exact H.trans (Nat.mul_le_mul_left _ hD')
  have hR':R'.Nonempty:=by
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,mul_zero] at hOut
    exact (not_le_of_gt (Finset.card_pos.mpr hR)) hOut
  exact ⟨P,hPsub,R',Finset.filter_subset _ _,hR',rfl,hPimg,hOut,hU⟩

end
end R532
