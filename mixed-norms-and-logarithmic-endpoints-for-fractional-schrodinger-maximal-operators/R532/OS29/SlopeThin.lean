module
public import R532.OS29.RichFiber

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Thin the real fine tube rows at each point using their actual slope
multiplicities. The surviving tubes are genuinely members of the initial
row, and the slope map is injective, not assumed. -/
theorem slope_thin {d s A:ℝ}(hd:0<d)(hd1:d≤1)(hs:0≤s)(hA:1≤A)
    (T:Finset TubeLabel)(hT:T.Nonempty)(hNC:slopeNC d s A T):
    ∃V⊆T,V.Nonempty ∧ d^(-s)/(2*A)≤V.card ∧ (V.card:ℝ)≤d^(-s) ∧
      slopeNC d s (4*A) V ∧ Set.InjOn (gridX d) V:=by
  let S:=T.image (gridX d)
  let w:=fun x=>((T.filter fun t=>gridX d t=x).card:ℝ)
  have hMass:∑x∈S,w x=T.card:=by dsimp [S,w]; exact_mod_cast (Finset.card_eq_sum_card_image (gridX d) T).symm
  have hTp:0<(T.card:ℝ):=by exact_mod_cast hT.card_pos
  have hNC':weightedLineNC d s A S w:=by
    intro u r hr
    rw [hMass]
    exact (weighted_image_count T (gridX d) (fun x=>|x-u|≤r)).trans_le (hNC u r hr)
  obtain ⟨X,hXS,hXl,hXu,hXNC⟩:=weighted_line_thin hd hd1 hs hA S w
    (fun _ _=>by dsimp [w]; positivity) (by rw [hMass]; exact hTp) hNC'
  have hX0:X.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<(X.card:ℝ) from
    (by positivity [hd] : 0<d^(-s)/(2*A)).trans_le hXl))
  have hRep:∀x∈X,∃t∈T,gridX d t=x:=fun x hx=>Finset.mem_image.mp (hXS hx)
  let f:ℝ→TubeLabel:=fun x=>if hx:x∈X then (hRep x hx).choose else 0
  have hf:∀x∈X,f x∈T∧gridX d (f x)=x:=by
    intro x hx; dsimp [f]; rw [dif_pos hx]; exact (hRep x hx).choose_spec
  have hInj:Set.InjOn f X:=by
    intro x hx y hy h
    have h':=congrArg (gridX d) h
    rwa [(hf x hx).2,(hf y hy).2] at h'
  let V:=X.image f
  have hVcard:V.card=X.card:=Finset.card_image_of_injOn hInj
  have hV0:V.Nonempty:=hX0.image _
  refine ⟨V,?_,hV0,by simpa [hVcard] using hXl,by simpa [hVcard] using hXu,?_,?_⟩
  · intro t ht; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht; exact (hf x hx).1
  · intro u r hr
    have he:(V.filter (fun t=>|gridX d t-u|≤r))=(X.filter (fun x=>|x-u|≤r)).image f:=by
      ext t; simp only [V,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,h⟩; exact ⟨x,⟨hx,by simpa [(hf x hx).2] using h⟩,rfl⟩
      · rintro ⟨x,⟨hx,h⟩,rfl⟩; exact ⟨⟨x,hx,rfl⟩,by simpa [(hf x hx).2] using h⟩
    rw [he,Finset.card_image_of_injOn (hInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),hVcard]
    exact hXNC u r hr
  · intro t ht u hu h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    rw [(hf x hx).2,(hf y hy).2] at h
    rw [h]

end
end R532.OS29
