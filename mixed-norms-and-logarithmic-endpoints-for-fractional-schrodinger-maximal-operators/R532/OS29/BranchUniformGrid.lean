module
public import R532.OS29.RegularUniform
public import R532.OS29.BranchRounding

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def branchUniformAt (P:Finset GridPoint)(m:ℕ):Prop:=
    ∃b:ℕ,0<b∧∀q∈P.image (coarseLabel m),(pointFiber m P q).card=b

theorem branch_coarse_comp (a b:ℕ)(p:GridPoint):
    coarseLabel a (coarseLabel b p)=coarseLabel (b+a) p:=by
  unfold coarseLabel
  rw [gridBase_add]
  apply Prod.ext <;> simp only
  · exact Int.ediv_ediv_of_nonneg (gridBase_pos b).le
  · exact Int.ediv_ediv_of_nonneg (gridBase_pos b).le

theorem branch_coarse_image (a b:ℕ)(P:Finset GridPoint):
    (P.image (coarseLabel b)).image (coarseLabel a)=P.image (coarseLabel (b+a)):=by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p hp
  exact branch_coarse_comp a b p

theorem branch_uniform_zero (P:Finset GridPoint):branchUniformAt P 0:=by
  refine ⟨1,by decide,?_⟩
  intro q hq
  have he:coarseLabel 0=id:=by funext p; simp [coarseLabel,gridBase]
  rw [he,Finset.image_id] at hq
  have h:pointFiber 0 P q={q}:=by ext p; simp [pointFiber,he,hq]; aesop
  rw [h]; simp

theorem branch_uniform_card {P:Finset GridPoint}{m b:ℕ}
    (h:∀q∈P.image (coarseLabel m),(pointFiber m P q).card=b):
    P.card=(P.image (coarseLabel m)).card*b:=by
  rw [Finset.card_eq_sum_card_image (coarseLabel m) P]
  exact Finset.sum_const_nat h

theorem branch_fiber_card_max (m:ℕ)(P:Finset GridPoint)(q:GridPoint):
    (pointFiber m P q).card≤2^(2*m):=by
  rw [←pointFiber_local_card]
  have h:=gridBox_card m (localPoints m P q) (by intro p hp; obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp; exact localLabel_box m v)
  rwa [←pow_mul,Nat.mul_comm] at h

/-- Actual weighted child uniformization: count loss depends only
on the local block width, not total depth. -/
theorem branch_uniform_child (m:ℕ)(P:Finset GridPoint)(hP:P.Nonempty):
    ∃Q⊆P,Q.Nonempty∧P.card≤2*(2*m+1)*Q.card∧branchUniformAt Q m:=by
  let S:=P.image (coarseLabel m)
  let w:=fun q=>(pointFiber m P q).card
  have hw:∀q∈S,w q≤2^(2*m):=fun q _=>branch_fiber_card_max m P q
  have hSum:∑q∈S,w q=P.card:=(Finset.card_eq_sum_card_image _ _).symm
  obtain ⟨V,hV,b,hb,hV0,hVmass,hRange⟩:=weighted_bucket S w (2*m) hw (by rw [hSum]; exact hP.card_pos)
  let F:=fun q:GridPoint=>if hq:q∈V then (Finset.exists_subset_card_eq (hRange q hq).1).choose else ∅
  have hF:∀q∈V,F q⊆pointFiber m P q∧(F q).card=b:=by
    intro q hq; dsimp [F]; rw [dif_pos hq]
    exact (Finset.exists_subset_card_eq (hRange q hq).1).choose_spec
  let Q:=V.biUnion F
  have hQs:Q⊆P:=by
    intro p hp; obtain ⟨q,hq,hp'⟩:=Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((hF q hq).1 hp')).1
  have hFDisj:(↑V:Set GridPoint).PairwiseDisjoint F:=by
    intro q hq r hr hqr
    change Disjoint (F q) (F r)
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hqr (((Finset.mem_filter.mp ((hF q hq).1 hp)).2).symm.trans (Finset.mem_filter.mp ((hF r hr).1 hp')).2)
  have hQcard:Q.card=V.card*b:=by
    rw [Finset.card_biUnion hFDisj]
    exact Finset.sum_const_nat (fun q hq=>(hF q hq).2)
  have hQ0:Q.Nonempty:=Finset.card_pos.mp (by rw [hQcard]; positivity)
  have hVsum:∑q∈V,(w q:ℝ)≤2*Q.card:=by
    rw [hQcard,Nat.cast_mul]
    calc
      _ ≤ ∑q∈V,2*(b:ℝ):=Finset.sum_le_sum fun q hq=>by exact_mod_cast (hRange q hq).2.le
      _ = _:=by simp [nsmul_eq_mul]; ring
  have hQmass:P.card≤2*(2*m+1)*Q.card:=by
    have h: (P.card:ℝ)≤(2:ℝ)*(2*m+1)*Q.card:=by
      calc
        _ = ∑q∈S,(w q:ℝ):=by exact_mod_cast hSum.symm
        _ ≤ ((2*m:ℕ)+1:ℝ)*(∑q∈V,(w q:ℝ)):=hVmass
        _ ≤ ((2*m:ℕ)+1:ℝ)*(2*Q.card):=mul_le_mul_of_nonneg_left hVsum (by positivity)
        _ = _:=by push_cast; ring
    exact_mod_cast h
  have hQimg:Q.image (coarseLabel m)=V:=by
    ext q
    constructor
    · intro hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      obtain ⟨r,hr,hp'⟩:=Finset.mem_biUnion.mp hp
      have hh:coarseLabel m p=r:=(Finset.mem_filter.mp ((hF r hr).1 hp')).2
      rwa [hh]
    · intro hq
      obtain ⟨p,hp⟩:=Finset.card_pos.mp (by rw [(hF q hq).2]; exact hb : 0<(F q).card)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_biUnion.mpr ⟨q,hq,hp⟩,(Finset.mem_filter.mp ((hF q hq).1 hp)).2⟩
  refine ⟨Q,hQs,hQ0,hQmass,b,hb,?_⟩
  intro q hq
  have hqV:q∈V:=by rwa [hQimg] at hq
  have he:pointFiber m Q q=F q:=by
    ext p
    constructor
    · intro hp
      obtain ⟨hpQ,hpq⟩:=Finset.mem_filter.mp hp
      obtain ⟨r,hr,hpF⟩:=Finset.mem_biUnion.mp hpQ
      have hpr:coarseLabel m p=r:=(Finset.mem_filter.mp ((hF r hr).1 hpF)).2
      rwa [hpr.symm.trans hpq] at hpF
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hqV,hp⟩,(Finset.mem_filter.mp ((hF q hqV).1 hp)).2⟩
  rw [he,(hF q hqV).2]

end
end R532.OS29
