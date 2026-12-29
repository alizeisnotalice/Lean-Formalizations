module
public import R532.ActualOSProductAxes
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spLift_grid {δ:ℝ}(hδ:0 < δ)(A:Finset ℤ):
    spGrid δ (spLift δ A)=A:=by
  unfold spGrid spLift
  rw [Finset.image_image]
  have he:spFloor δ ∘ (fun z:ℤ=>δ*(z:ℝ))=id:=by
    funext z
    show ⌊δ*(z:ℝ)/δ⌋=z
    rw [mul_comm δ,mul_div_cancel_right₀ _ hδ.ne']
    exact Int.floor_intCast z
  rw [he,Finset.image_id]

theorem spLift_count {δ:ℝ}(hδ:0 < δ)(A:Finset ℤ):
    spN δ (spLift δ A)=A.card:=by rw [spN,spLift_grid hδ]

theorem spDil_one (X:Finset ℝ):spDil 1 X=X:=by simp [spDil]

theorem spDil_comp (a b:ℝ)(X:Finset ℝ):
    spDil a (spDil b X)=spDil (a*b) X:=by
  unfold spDil
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x hx
  simp [mul_assoc]

theorem spDil_add (a:ℝ)(X Y:Finset ℝ):
    spDil a (X+Y)=spDil a X+spDil a Y:=by
  unfold spDil
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp ht
    exact Finset.mem_add.mpr ⟨a*x,Finset.mem_image_of_mem _ hx,a*y,Finset.mem_image_of_mem _ hy,by ring⟩
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,by ring⟩

theorem spDil_sub (a:ℝ)(X Y:Finset ℝ):
    spDil a (X-Y)=spDil a X-spDil a Y:=by
  unfold spDil
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_sub.mp ht
    exact Finset.mem_sub.mpr ⟨a*x,Finset.mem_image_of_mem _ hx,a*y,Finset.mem_image_of_mem _ hy,by ring⟩
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_sub.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x-y,Finset.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩,by ring⟩

theorem spDil_inv {a:ℝ}(ha:a≠0)(X:Finset ℝ):spDil a⁻¹ (spDil a X)=X:=by rw [spDil_comp,inv_mul_cancel₀ ha,spDil_one]

theorem spN_dil_lower {δ:ℝ}(hδ:0 < δ){a:ℝ}(ha:a≠0)(X:Finset ℝ):
    spN δ X ≤ (2*|a⁻¹|+3)*spN δ (spDil a X):=by
  have H:=spN_dil_upper hδ a⁻¹ (spDil a X)
  rwa [spDil_inv ha] at H

/-- Literal inverse image of an actual selected dilated real set. -/
theorem spDil_lift_subset {a:ℝ}(ha:a≠0)(X Y:Finset ℝ)(hY:Y⊆spDil a X):
    ∃X'⊆X,spDil a X'=Y:=by
  refine ⟨X.filter (fun x=>a*x∈Y),Finset.filter_subset _ _,?_⟩
  unfold spDil
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hY hy)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩

end
end R532
