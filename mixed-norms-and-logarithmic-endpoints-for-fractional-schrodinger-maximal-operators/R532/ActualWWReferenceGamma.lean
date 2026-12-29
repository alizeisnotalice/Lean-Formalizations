module
public import R532.ActualWWCoarseShadeCounting
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Selected actual branching profile supplies the stronger coarse
absolute gamma bound on the full reference shade, not the weaker
bound obtained merely by dividing the fine gamma by a fibre size. -/
theorem ww_actual_reference_parent_gamma {m N M:ℕ}{s A C β Γ:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N)(hβ:0 ≤ β)(hΓ:0 ≤ Γ)
    (hNC:∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 → 
      (((wwNodeSet (2^m) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*b))^β):
    ∀a r:ℝ,delta (m*b) ≤ r → 
      (((wwGlobalParentSlopes (m*(N-b)) (H.rows p)).filter (fun i:ℤ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*b))^β:=by
  intro a r hr
  let S:=wwGlobalParentSlopes (m*(N-b)) (H.rows p)
  let W:=S.image (fun a:ℤ=>(a,(0:ℤ)))
  have hProj:W.image Prod.fst=S:=by simp[W,Finset.image_image,Function.comp_def]
  have hS:S=((wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ))):=by
    have h:=(ww_actual_coarse_shade_profile H hp hb (coarseLabel (m*(N-b))) (fun _ _=>rfl)).1
    simpa only [S,wwGlobalParentSlopes,Finset.image_image,Function.comp_def] using h
  have hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel):=by
    intro T hT U hU he
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hU
    exact Prod.ext he rfl
  have H':=ww_actual_coarse_shade_KT H hp hb hβ hΓ W (hProj.trans hS) hInj hNC a r hr
  have he:((S.filter (fun i:ℤ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).image (fun i=>(i,(0:ℤ))))=W.filter (fun T=>|gridX (delta (m*b)) T-a| ≤ r):=by
    ext T;constructor
    · intro hT;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    · intro hT;obtain ⟨hT,hR⟩:=Finset.mem_filter.mp hT
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hR⟩)
  rw[←he,Finset.card_image_of_injective _ (fun i j h=>congrArg Prod.fst h)] at H'
  exact H'

end
end R532.OS29
