module
public import R532.ActualRWMultiScaleRetention

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem rwMulti_parent_fiber_image (a b:ℕ)(P:Finset GridPoint)(q:GridPoint):
    pointFiber a (P.image (coarseLabel b)) q=(pointFiber (b+a) P q).image (coarseLabel b):=by
  ext p
  constructor
  · intro hp
    obtain ⟨hp',he⟩:=Finset.mem_filter.mp hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp'
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,(rwMulti_coarse_comp a b r).symm.trans he⟩,rfl⟩
  · intro hp
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hr',he⟩:=Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,hr',rfl⟩,(rwMulti_coarse_comp a b r).trans he⟩

/-- Uniform leaf fibers descend exactly to the coarser physical point tree. -/
theorem rwMulti_uniform_coarse {P:Finset GridPoint}(hP:P.Nonempty){a b:ℕ}
    (h₁:rwMultiUniform P b)(h₂:rwMultiUniform P (b+a)):
    rwMultiUniform (P.image (coarseLabel b)) a:=by
  obtain ⟨k,hk,hK⟩:=h₁
  obtain ⟨l,hl,hL⟩:=h₂
  let Q:=P.image (coarseLabel b)
  have hQ:Q.Nonempty:=hP.image _
  have H:∀q∈Q.image (coarseLabel a), (pointFiber a Q q).card*k=l:=by
    intro q hq
    have hq':q∈P.image (coarseLabel (b+a)):=by simpa [Q,rwMulti_coarse_image] using hq
    let F:=pointFiber (b+a) P q
    have hf:F.image (coarseLabel b)=pointFiber a Q q:=(rwMulti_parent_fiber_image a b P q).symm
    have hFE:∀p∈F.image (coarseLabel b),(pointFiber b F p).card=k:=by
      intro p hp
      obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hp
      obtain ⟨hrP,hrQ⟩:=Finset.mem_filter.mp hr
      have heq:pointFiber b F p=pointFiber b P p:=by
        ext z
        simp only [F,pointFiber,Finset.mem_filter]
        constructor
        · intro H; exact ⟨H.1.1,H.2⟩
        · intro H
          refine ⟨⟨H.1,?_⟩,H.2⟩
          rw [←rwMulti_coarse_comp a b, H.2,←he,rwMulti_coarse_comp]
          exact hrQ
      rw [heq]
      exact hK p (Finset.mem_image.mpr ⟨r,hrP,he⟩)
    have h:=rwMulti_reference_card hFE
    rw [hf,hL q hq'] at h
    exact h.symm
  obtain ⟨q,hq⟩:=hQ.image (coarseLabel a)
  let k' := (pointFiber a Q q).card
  have hk':0<k':=by
    have h:= H q hq
    by_contra! H
    have he:(pointFiber a Q q).card=0:=by simpa only [Nat.le_zero,k'] using H
    rw [he,zero_mul] at h
    omega
  refine ⟨k',hk',?_⟩
  intro p hp
  exact Nat.eq_of_mul_eq_mul_right hk ((H p hp).trans (H q hq).symm)

theorem rwMulti_local_count (m:ℕ)(P:Finset GridPoint)(q:GridPoint):
    ((pointFiber m P q).image (localLabel m)).card=(pointFiber m P q).card:=by
  apply Finset.card_image_of_injOn
  intro p hp r hr he
  exact localLabel_injective ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm) he

theorem rwMulti_lift_points (m:ℕ){P:Finset GridPoint}{Q:Finset GridPoint}
    (hQ:Q⊆P.image (coarseLabel m)):
    (P.filter (fun p=>coarseLabel m p∈Q)).image (coarseLabel m)=Q:=by
  ext q
  constructor
  · rintro H;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp H;exact (Finset.mem_filter.mp hp).2
  · intro hq
    obtain ⟨p,hp,h⟩:=Finset.mem_image.mp (hQ hq)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,h.symm ▸ hq⟩,h⟩

theorem rwMulti_lift_fiber (m:ℕ)(P Q:Finset GridPoint){q:GridPoint}(hq:q∈Q):
    pointFiber m (P.filter (fun p=>coarseLabel m p∈Q)) q=pointFiber m P q:=by
  ext p
  simp only [pointFiber,Finset.mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩

/-- Lifting a coarse selection with pointwise fiber retention recovers
global fine mass; uniformity is used only for the original reference. -/
theorem rwMulti_lift_mass {m:ℕ}{P₀ P:Finset GridPoint}
    (hP:P⊆P₀)(hU:rwMultiUniform P₀ m){L K:ℝ}(hL:0<L)(hK:0<K)
    (hQ:((P₀.image (coarseLabel m)).card:ℝ)≤K*(P.image (coarseLabel m)).card)
    (hF:∀q∈P.image (coarseLabel m),((pointFiber m P₀ q).card:ℝ)≤L*(pointFiber m P q).card):
    (P₀.card:ℝ)≤(K*L)*P.card:=by
  obtain ⟨b,hb,hB⟩:=hU
  have hS:(P.card:ℝ)=∑q∈P.image (coarseLabel m),((pointFiber m P q).card:ℝ):=by
    exact_mod_cast Finset.card_eq_sum_card_image (coarseLabel m) P
  have hS₀:(P₀.card:ℝ)=(P₀.image (coarseLabel m)).card*b:=by
    exact_mod_cast rwMulti_reference_card hB
  rw [hS₀,hS,show K*L=K*L by rfl,mul_assoc,Finset.mul_sum]
  calc
    _ ≤ (K*((P.image (coarseLabel m)).card:ℝ))*b:=mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = K*(∑_q∈P.image (coarseLabel m),(b:ℝ)):=by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ K*(∑q∈P.image (coarseLabel m),L*((pointFiber m P q).card:ℝ)):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun q hq=>by
        rw [←hB q (Finset.image_subset_image hP hq)]
        exact hF q hq)) hK.le
    _ = _:=by
      rw [←Finset.mul_sum] <;> ring

end
end R532.OS29
