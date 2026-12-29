module
public import R532.ActualOS23PopularDirection

@[expose] public section
namespace R532.OS23
open Set Finset Filter
open R532.OS29
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem os23_projection_many {n:ℕ}{s t σ e W:ℝ}
    (h:os23SignedProjectionAt n s t σ e W)
    (P:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p∈P,inBox n p)
    (hReg:regularCover n t ((delta n)^(-e)) P)
    (E:Finset ℝ)(hE:E.Nonempty)(hEbox:∀θ∈E,|θ|≤1)
    (hGrid:∀θ∈E,∃k:ℤ,θ=delta n*k)
    (hNC:lineNC (delta n) s ((delta n)^(-e)/2) E):
    ∃F⊆E,(E.card:ℝ)/2≤F.card∧
      ∀θ∈F,((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ)<(delta n)^(-t+e):=by
  let F:=E.filter fun θ=>((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ)<(delta n)^(-t+e)
  let B:=E.filter fun θ=>¬((projectionHigh n θ W ((delta n)^(-σ)) P).card:ℝ)<(delta n)^(-t+e)
  have hSum:F.card+B.card=E.card:=by
    exact Finset.card_filter_add_card_filter_not _
  have hMass:(E.card:ℝ)/2≤F.card:=by
    by_contra! hab
    have hs:(F.card:ℝ)+(B.card:ℝ)=E.card:=by exact_mod_cast hSum
    have hBp:0<(B.card:ℝ):=by linarith [show 0<(E.card:ℝ) by exact_mod_cast hE.card_pos]
    have hB:B.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hBp)
    have hBM:(E.card:ℝ)≤2*B.card:=by linarith
    have hBsub:B⊆E:=Finset.filter_subset _ _
    have hBNC:lineNC (delta n) s ((delta n)^(-e)) B:=by
      have hh:=os23_lineNC_subset (delta_pos n) (div_nonneg (Real.rpow_nonneg (delta_pos n).le _) (by norm_num))
        hBsub hBM hNC
      simpa using hh
    obtain ⟨θ,hθ,hθgood⟩:=h P hP hBox hReg B hB (fun θ hθ=>hEbox θ (hBsub hθ)) (fun θ hθ=>hGrid θ (hBsub hθ)) hBNC
    exact (Finset.mem_filter.mp hθ).2 hθgood
  exact ⟨F,Finset.filter_subset _ _,hMass,fun θ hθ=>(Finset.mem_filter.mp hθ).2⟩

theorem os23_swap_inj:Function.Injective (Prod.swap:GridPoint→GridPoint):=by
  intro p q h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem os23_swap_regular {n:ℕ}{t K:ℝ}{P:Finset GridPoint}(h:regularCover n t K P):
    regularCover n t K (P.image Prod.swap):=by
  intro j hj k hk hjk q
  have hI:(P.image Prod.swap).image (coarseLabel (n-k))=(P.image (coarseLabel (n-k))).image Prod.swap:=by
    rw [Finset.image_image,Finset.image_image]
    rfl
  rw [hI]
  let R:=P.image (coarseLabel (n-k))
  have hF:pointFiber (k-j) (R.image Prod.swap) q=(pointFiber (k-j) R q.swap).image Prod.swap:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR,hq⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hpR,rfl⟩:=Finset.mem_image.mp hxR
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hpR,Prod.ext (congrArg Prod.snd hq) (congrArg Prod.fst hq)⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hp,hq⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,Prod.ext (congrArg Prod.snd hq) (congrArg Prod.fst hq)⟩
  change ((pointFiber (k-j) (R.image Prod.swap) q).card:ℝ)≤_
  rw [hF,Finset.card_image_of_injective _ os23_swap_inj]
  exact h j hj k hk hjk q.swap

end
end R532.OS23
