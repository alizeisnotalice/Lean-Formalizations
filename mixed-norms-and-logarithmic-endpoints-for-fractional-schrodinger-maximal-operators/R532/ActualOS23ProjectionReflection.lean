module
public import R532.ActualOS23NiceRetention

@[expose] public section
namespace R532.OS23
open Set Finset Filter
open R532.OS29
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def os23Reflect (n:ℕ)(p:GridPoint):GridPoint:=(gridBase n-1-p.1,p.2)
theorem os23_reflect_inj (n:ℕ):Function.Injective (os23Reflect n):=by
  intro p q h
  apply Prod.ext
  · have hh:=congrArg Prod.fst h; dsimp [os23Reflect] at hh;omega
  · have hh:=congrArg Prod.snd h; exact hh

theorem os23_reflect_box {n:ℕ}{p:GridPoint}(hp:inBox n p):inBox n (os23Reflect n p):=by
  obtain ⟨ha,hb,hc,hd⟩:=hp
  exact ⟨by unfold os23Reflect;dsimp;omega,by unfold os23Reflect;dsimp;omega,hc,hd⟩

theorem os23_reflect_coarse (n m:ℕ)(p:GridPoint):
    coarseLabel m (os23Reflect (n+m) p)=os23Reflect n (coarseLabel m p):=by
  apply Prod.ext
  · unfold coarseLabel os23Reflect
    simp only
    rw [gridBase_add]
    have hp:=gridBase_pos m
    have hlow: (p.1/gridBase m)*gridBase m≤p.1:=Int.ediv_mul_le _ hp.ne'
    have hhi:p.1<(p.1/gridBase m+1)*gridBase m:=by
      have hh:p.1/gridBase m<p.1/gridBase m+1:=by omega
      exact (Int.ediv_lt_iff_lt_mul hp).1 hh
    apply le_antisymm
    · have hlt:(gridBase n*gridBase m-1-p.1)/gridBase m<gridBase n-1-p.1/gridBase m+1:=by
        apply (Int.ediv_lt_iff_lt_mul hp).2
        nlinarith
      omega
    · apply (Int.le_ediv_iff_mul_le hp).2
      nlinarith
  · rfl

theorem os23_reflect_regular {n:ℕ}{t K:ℝ}{P:Finset GridPoint}(h:regularCover n t K P):
    regularCover n t K (P.image (os23Reflect n)):=by
  intro j hj k hk hjk q
  have he: (P.image (os23Reflect n)).image (coarseLabel (n-k))=
      (P.image (coarseLabel (n-k))).image (os23Reflect k):=by
    rw [Finset.image_image,Finset.image_image]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [←os23_reflect_coarse,show k+(n-k)=n by omega]
  rw [he]
  let R:=P.image (coarseLabel (n-k))
  have hEq:pointFiber (k-j) (R.image (os23Reflect k)) q =
      (pointFiber (k-j) R (os23Reflect j q)).image (os23Reflect k):=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxp,hxq⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxp
      have hh:=os23_reflect_coarse j (k-j) p
      rw [show j+(k-j)=k by omega,hxq] at hh
      have hInv:∀p:GridPoint,os23Reflect j (os23Reflect j p)=p:=by
        intro p;apply Prod.ext <;> simp [os23Reflect]
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,by rw [hh,hInv]⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hpR,hpq⟩:=Finset.mem_filter.mp hp
      have hh:=os23_reflect_coarse j (k-j) p
      rw [show j+(k-j)=k by omega,hpq] at hh
      have hInv:os23Reflect j (os23Reflect j q)=q:=by apply Prod.ext <;> simp [os23Reflect]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpR,hh.trans hInv⟩
  change ((pointFiber (k-j) (R.image (os23Reflect k)) q).card:ℝ)≤_
  rw [hEq,Finset.card_image_of_injective _ (os23_reflect_inj k)]
  exact h j hj k hk hjk _

theorem os23_reflect_projection (n:ℕ)(θ:ℝ)(p:GridPoint):
    regularProjection n (-θ) (os23Reflect n p)=regularProjection n θ p-θ*(1-delta n):=by
  unfold regularProjection gridX gridY os23Reflect
  simp only
  push_cast
  have hh:=delta_mul_base n
  simp only [mul_sub,hh]
  ring

theorem os23_reflect_near (n:ℕ)(θ W:ℝ)(P:Finset GridPoint)(p:GridPoint):
    projectionNear n (-θ) W (P.image (os23Reflect n)) (os23Reflect n p)=
      (projectionNear n θ W P p).image (os23Reflect n):=by
  ext x
  constructor
  · intro hx
    obtain ⟨hxP,hxd⟩:=Finset.mem_filter.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hxP
    rw [os23_reflect_projection,os23_reflect_projection,sub_sub_sub_cancel_right] at hxd
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hxd⟩,rfl⟩
  · intro hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hqP,hqd⟩:=Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqP,?_⟩
    rwa [os23_reflect_projection,os23_reflect_projection,sub_sub_sub_cancel_right]

theorem os23_reflect_high (n:ℕ)(θ W M:ℝ)(P:Finset GridPoint):
    projectionHigh n (-θ) W M (P.image (os23Reflect n))=
      (projectionHigh n θ W M P).image (os23Reflect n):=by
  ext x
  constructor
  · intro hx
    obtain ⟨hxP,hxM⟩:=Finset.mem_filter.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
    rw [os23_reflect_near,Finset.card_image_of_injective _ (os23_reflect_inj n)] at hxM
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hxM⟩,rfl⟩
  · intro hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hpP,hpM⟩:=Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,?_⟩
    rwa [os23_reflect_near,Finset.card_image_of_injective _ (os23_reflect_inj n)]

end
end R532.OS23
