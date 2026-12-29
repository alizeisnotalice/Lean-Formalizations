module
public import R532.OS29.BranchUniformGrid

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def branchLift (d:ℕ)(P Q:Finset GridPoint):Finset GridPoint:=
    P.filter (fun p=>coarseLabel d p∈Q)

theorem branch_lift_image {d:ℕ}{P Q:Finset GridPoint}(hQ:Q⊆P.image (coarseLabel d)):
    (branchLift d P Q).image (coarseLabel d)=Q:=by
  ext q
  constructor
  · intro hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq; exact (Finset.mem_filter.mp hp).2
  · intro hq; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQ hq)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hq⟩,rfl⟩

theorem branch_lift_fiber {d k:ℕ}{P Q:Finset GridPoint}(hkd:k≤d)
    {q:GridPoint}(hq:q∈(branchLift d P Q).image (coarseLabel k)):
    pointFiber k (branchLift d P Q) q=pointFiber k P q:=by
  obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
  ext r
  simp only [branchLift,pointFiber,Finset.mem_filter]
  constructor
  · intro h; exact ⟨h.1.1,h.2⟩
  · intro h
    have he:coarseLabel d r=coarseLabel d p:=by
      rw [show d=k+(d-k) by omega,←branch_coarse_comp,←branch_coarse_comp,h.2,hpq]
    exact ⟨⟨h.1,he ▸ (Finset.mem_filter.mp hp).2⟩,h.2⟩

theorem branch_lift_uniform_small {d k:ℕ}{P Q:Finset GridPoint}(hkd:k≤d)
    (h:branchUniformAt P k):branchUniformAt (branchLift d P Q) k:=by
  obtain ⟨b,hb,hB⟩:=h
  refine ⟨b,hb,?_⟩
  intro q hq; rw [branch_lift_fiber hkd hq]
  exact hB q (Finset.image_subset_image (Finset.filter_subset _ _) hq)

theorem branch_fiber_parent_image (a b:ℕ)(P:Finset GridPoint)(q:GridPoint):
    (pointFiber (b+a) P q).image (coarseLabel b)=pointFiber a (P.image (coarseLabel b)) q:=by
  ext p
  constructor
  · intro hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hrP,hrq⟩:=Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,hrP,rfl⟩,(branch_coarse_comp a b r).trans hrq⟩
  · intro hp
    obtain ⟨hp',he⟩:=Finset.mem_filter.mp hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp'
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,(branch_coarse_comp a b r).symm.trans he⟩,rfl⟩

theorem branch_larger_fiber_count {d w b:ℕ}{P:Finset GridPoint}
    (hb:∀q∈P.image (coarseLabel d),(pointFiber d P q).card=b)(q:GridPoint):
    (pointFiber (d+w) P q).card=(pointFiber w (P.image (coarseLabel d)) q).card*b:=by
  let R:=pointFiber (d+w) P q
  have h:∀p∈R.image (coarseLabel d),(pointFiber d R p).card=b:=by
    intro p hp
    have hpP:p∈P.image (coarseLabel d):=Finset.image_subset_image (Finset.filter_subset _ _) hp
    have he:pointFiber d R p=pointFiber d P p:=by
      obtain ⟨r,hr,hrp⟩:=Finset.mem_image.mp hp
      ext v
      simp only [R,pointFiber,Finset.mem_filter] at hr ⊢
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · intro h
        refine ⟨⟨h.1,?_⟩,h.2⟩
        rw [←branch_coarse_comp w d,h.2,←hrp,branch_coarse_comp]
        exact hr.2
    rw [he]
    exact hb p hpP
  rw [←branch_fiber_parent_image w d P q]
  exact branch_uniform_card h

theorem branch_uniform_step {P:Finset GridPoint}{d w:ℕ}(hP:P.Nonempty)(hU:branchUniformAt P d):
    ∃P'⊆P,P'.Nonempty∧P.card≤2*(2*w+1)*P'.card∧branchUniformAt P' (d+w)∧
      (∀k≤d,branchUniformAt P k→branchUniformAt P' k):=by
  obtain ⟨b,hb,hB⟩:=hU
  let Q:=P.image (coarseLabel d)
  obtain ⟨R,hR,hR0,hRmass,hRU⟩:=branch_uniform_child w Q (hP.image _)
  let P':=branchLift d P R
  have hP's:P'⊆P:=Finset.filter_subset _ _
  have hP'img:P'.image (coarseLabel d)=R:=branch_lift_image hR
  have hP'0:P'.Nonempty:=by rw [←hP'img] at hR0; exact Finset.Nonempty.of_image hR0
  have hB':∀q∈P'.image (coarseLabel d),(pointFiber d P' q).card=b:=by
    intro q hq; rw [branch_lift_fiber le_rfl hq]; exact hB q (Finset.image_subset_image hP's hq)
  have hMass:P.card≤2*(2*w+1)*P'.card:=by
    rw [branch_uniform_card hB,branch_uniform_card hB',hP'img]
    simpa [Q,Nat.mul_assoc] using Nat.mul_le_mul_right b hRmass
  obtain ⟨l,hl,hL⟩:=hRU
  have hNew:branchUniformAt P' (d+w):=by
    refine ⟨l*b,Nat.mul_pos hl hb,?_⟩
    intro q hq
    rw [branch_larger_fiber_count hB',hP'img,hL]
    rwa [←hP'img,branch_coarse_image]
  exact ⟨P',hP's,hP'0,hMass,hNew,fun k hk=>branch_lift_uniform_small hk⟩

/-- Uniformity at every physical block endpoint, with actual
exponential-in-number-of-blocks loss (polynomial in width). -/
theorem actual_branch_uniform_tree (w m:ℕ)(P:Finset GridPoint)(hP:P.Nonempty):
    ∃Q⊆P,Q.Nonempty∧P.card≤(2*(2*w+1))^m*Q.card∧∀j≤m,branchUniformAt Q (w*j):=by
  induction m with
  |zero=>
    refine ⟨P,Finset.Subset.rfl,hP,by simp,?_⟩
    intro j hj
    have h:j=0:=by omega
    subst j
    simpa using branch_uniform_zero P
  |succ m ih=>
    obtain ⟨Q,hQ,hQ0,hQMass,hQU⟩:=ih
    obtain ⟨R,hR,hR0,hRmass,hRU,hOld⟩:=branch_uniform_step (w:=w) hQ0 (hQU m le_rfl)
    refine ⟨R,hR.trans hQ,hR0,?_,?_⟩
    · calc
        _ ≤ _:=hQMass
        _ ≤ (2*(2*w+1))^m*(2*(2*w+1)*R.card):=Nat.mul_le_mul_left _ hRmass
        _ = _:=by rw [pow_succ]; ring
    · intro j hj
      by_cases hh:j≤m
      · exact hOld (w*j) (Nat.mul_le_mul_left _ hh) (hQU j hh)
      · have he:j=m+1:=by omega
        simpa [he,Nat.mul_succ] using hRU

end
end R532.OS29
