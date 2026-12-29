module
public import R532.OS23.ProjectionChart

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def gridTranslate (q:GridPoint)(d:ℕ)(p:GridPoint):GridPoint:=
    (p.1+q.1*gridBase d,p.2+q.2*gridBase d)

theorem gridTranslate_inj (q:GridPoint)(d:ℕ):Function.Injective (gridTranslate q d):=by
  intro p p' h
  apply Prod.ext
  · have hh:=congrArg Prod.fst h; exact add_right_cancel hh
  · have hh:=congrArg Prod.snd h; exact add_right_cancel hh

theorem gridTranslate_coarse (q:GridPoint)(d e:ℕ)(p:GridPoint):
    coarseLabel e (gridTranslate q (d+e) p)=gridTranslate q d (coarseLabel e p):=by
  unfold coarseLabel gridTranslate
  simp only [gridBase_add,Prod.mk.injEq]
  constructor <;> rw [←mul_assoc,Int.add_mul_ediv_right _ _ (gridBase_pos e).ne']

theorem gridTranslate_reconstruct {m:ℕ}{p q:GridPoint}(hp:coarseLabel m p=q):
    gridTranslate q m (localLabel m p)=p:=by
  rw [←hp]
  apply Prod.ext
  · unfold gridTranslate localLabel coarseLabel
    simp only
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  · unfold gridTranslate localLabel coarseLabel
    simp only
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _

theorem regular_cover_local {n m:ℕ}{t K:ℝ}{P W:Finset GridPoint}{q:GridPoint}
    (h:regularCover (n+m) t K P)(hW:W⊆pointFiber m P q):
    regularCover m t K (W.image (localLabel m)):=by
  intro j hj k hk hjk z
  let S:=pointFiber (k-j) ((W.image (localLabel m)).image (coarseLabel (m-k))) z
  let T:=pointFiber ((n+k)-(n+j)) (P.image (coarseLabel ((n+m)-(n+k)))) (gridTranslate q j z)
  have hsub:S.image (gridTranslate q k)⊆T:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hxS,hxz⟩:=Finset.mem_filter.mp hx
    obtain ⟨r,hr,hrx⟩:=Finset.mem_image.mp hxS
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hr
    obtain ⟨hpP,hpq⟩:=Finset.mem_filter.mp (hW hp)
    have he:gridTranslate q m (localLabel m p)=p:=gridTranslate_reconstruct hpq
    have he':gridTranslate q k (coarseLabel (m-k) (localLabel m p))=coarseLabel (m-k) p:=by
      rw [←gridTranslate_coarse,show k+(m-k)=m by omega,he]
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [←hrx,he',show n+m-(n+k)=m-k by omega]
      exact Finset.mem_image_of_mem _ hpP
    · have hh:=gridTranslate_coarse q j (k-j) x
      rw [show j+(k-j)=k by omega,hxz] at hh
      rwa [show n+k-(n+j)=k-j by omega]
  have hh:((S.image (gridTranslate q k)).card:ℝ)≤T.card:=by exact_mod_cast Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (gridTranslate_inj q k)] at hh
  exact hh.trans (by
    have hT:=h (n+j) (by omega) (n+k) (by omega) (by omega) (gridTranslate q j z)
    rw [show n+k-(n+j)=k-j by omega] at hT
    dsimp [T]
    rwa [show n+k-(n+j)=k-j by omega])

theorem regular_cover_local_points {n m:ℕ}{t K:ℝ}{P:Finset GridPoint}{q:GridPoint}
    (h:regularCover (n+m) t K P):
    regularCover m t K ((pointFiber m P q).image (localLabel m)):=
  regular_cover_local h Finset.Subset.rfl

theorem regular_cover_root_count {n:ℕ}{t K:ℝ}{P:Finset GridPoint}(hBox:∀p∈P,inBox n p)
    (h:regularCover n t K P):((P.card:ℝ))≤K*(delta n)^(-t):=by
  have hh:=regular_cover_fiber (j:=0) (Nat.zero_le n) h (0,0)
  have he:pointFiber n P (0,0)=P:=by
    ext p
    simp only [pointFiber,Finset.mem_filter]
    constructor
    · exact And.left
    · intro hp
      obtain ⟨h1,h2,h3,h4⟩:=hBox p hp
      refine ⟨hp,?_⟩
      unfold coarseLabel
      apply Prod.ext
      · exact Int.ediv_eq_zero_of_lt_abs h1 (by simpa [abs_of_pos (gridBase_pos n)] using h2)
      · exact Int.ediv_eq_zero_of_lt_abs h3 (by simpa [abs_of_pos (gridBase_pos n)] using h4)
  simpa [he] using hh

end
end R532.OS23
