module
public import R532.OS23.ProjectionProperty

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem local_high_fiber_capture {k d:ℕ}{P:Finset GridPoint}{q:GridPoint}{θ θ' W A M:ℝ}
    (hW:0≤W)(hθ:|θ-θ'|≤A*delta (d+4)):
    ((pointFiber d (localTubeHigh (k+d) θ W (4*delta k) M P) q).card:ℝ)≤
      (projectionHigh (d+4) θ' (W+A) M
      ((projectionPatch d P q).image (gridTranslate (patchShift q) d))).card:=by
  let V:=pointFiber d (localTubeHigh (k+d) θ W (4*delta k) M P) q
  let T:=gridTranslate (patchShift q) d
  have hsub:V.image T⊆projectionHigh (d+4) θ' (W+A) M ((projectionPatch d P q).image T):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hxH,hxq⟩:=Finset.mem_filter.mp hx
    obtain ⟨hxP,hxM⟩:=Finset.mem_filter.mp hxH
    exact projection_local_patch_high hxP hxq hW hθ hxM
  have h:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (gridTranslate_inj _ _)] at h
  exact_mod_cast h

theorem local_high_partition_bound {k d:ℕ}{P:Finset GridPoint}{θ W M:ℝ}:
    ((localTubeHigh (k+d) θ W (4*delta k) M P).card:ℝ)=
      ∑q∈P.image (coarseLabel d),((pointFiber d (localTubeHigh (k+d) θ W (4*delta k) M P) q).card:ℝ):=by
  let F:=localTubeHigh (k+d) θ W (4*delta k) M P
  have hsub:F⊆P:=Finset.filter_subset _ _
  have h:=Finset.card_eq_sum_card_fiberwise (f:=coarseLabel d) (s:=F) (t:=P.image (coarseLabel d))
    (fun p hp=>Finset.mem_image_of_mem _ (hsub hp))
  exact_mod_cast h

/-- The actual averaging of localized high multiplicity over a finite
direction reference. Every dense subfamily is tested on *the same*
genuine rescaled compact grid patch. -/
theorem projection_local_mean {ι:Type*}{k d:ℕ}{t K W A M a b:ℝ}
    (hK:1≤K)(hW:0≤W)(ha:0<a)(hb:0≤b)
    {P:Finset GridPoint}(hBox:∀p∈P,inBox (k+d) p)(hReg:regularCover (k+d) t K P)
    (E:Finset ι)(θ θ':ι → ℝ)(hθ:∀x∈E,|θ x-θ' x|≤A*delta (d+4))
    (hGood:∀q∈P.image (coarseLabel d),∀F⊆E,F.Nonempty → a*E.card ≤ F.card → 
      ∃x∈F,((projectionHigh (d+4) (θ' x) (W+A) M
          ((projectionPatch d P q).image (gridTranslate (patchShift q) d))).card:ℝ)<b):
    ∑x∈E,((localTubeHigh (k+d) (θ x) W (4*delta k) M P).card:ℝ)≤
      (K*(delta k)^(-t))*(b+a*K*(delta d)^(-t))*E.card:=by
  let Q:=P.image (coarseLabel d)
  let B:=fun x:ι=>localTubeHigh (k+d) (θ x) W (4*delta k) M P
  have hC:0≤K*(delta d)^(-t):=mul_nonneg (by linarith) (Real.rpow_nonneg (delta_pos _).le _)
  have hEach:∀q∈Q,∑x∈E,((pointFiber d (B x) q).card:ℝ)≤(b+a*(K*(delta d)^(-t)))*E.card:=by
    intro q hq
    apply finite_small_average ha hb hC (fun x hx=>Nat.cast_nonneg _) (fun x hx=>?_ ) (fun F hF hF0 hMass=>?_)
    · have hsub:pointFiber d (B x) q⊆pointFiber d P q:=Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((pointFiber d (B x) q).card:ℝ)≤(pointFiber d P q).card).trans (by simpa using regular_cover_fiber (j:=k) (by omega) hReg q)
    · obtain ⟨x,hx,hVal⟩:=hGood q hq F hF hF0 hMass
      exact ⟨x,hx,(local_high_fiber_capture (k:=k) hW (hθ x (hF hx))).trans_lt hVal⟩
  have hQbox:∀q∈Q,inBox k q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact coarseLabel_box_general k d (hBox p hp)
  have hQ:((Q.card):ℝ)≤K*(delta k)^(-t):=regular_cover_root_count hQbox (regular_cover_coarse hReg)
  have hEq:(∑x∈E,((B x).card:ℝ))=∑q∈Q,∑x∈E,((pointFiber d (B x) q).card:ℝ):=by
    simp only [B,local_high_partition_bound,Q]
    exact Finset.sum_comm
  change (∑x∈E,((B x).card:ℝ))≤_
  rw [hEq]
  calc
    _ ≤ ∑q∈Q,(b+a*(K*(delta d)^(-t)))*E.card:=Finset.sum_le_sum hEach
    _ = Q.card*((b+a*(K*(delta d)^(-t)))*E.card):=by simp [nsmul_eq_mul]
    _ ≤ _:=by
      have hN:0≤(b+a*(K*(delta d)^(-t)))*E.card:=mul_nonneg (add_nonneg hb (mul_nonneg ha.le hC)) (by positivity)
      calc
        _ ≤ K*(delta k)^(-t)*((b+a*(K*(delta d)^(-t)))*E.card):=mul_le_mul_of_nonneg_right hQ hN
        _ = _:=by ring

end
end R532.OS23
