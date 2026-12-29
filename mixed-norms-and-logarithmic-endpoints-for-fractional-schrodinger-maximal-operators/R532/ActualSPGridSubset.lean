module
public import R532.ActualOSProductBSG
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spIsGrid (δ:ℝ)(X:Finset ℝ):Prop:=∀x∈X,∃z:ℤ,x=δ*(z:ℝ)

theorem spIsGrid_lift (δ:ℝ)(A:Finset ℤ):spIsGrid δ (spLift δ A):=by
  intro x hx
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  exact ⟨z,rfl⟩

theorem spIsGrid_mono {δ:ℝ}{X Y:Finset ℝ}(hY:spIsGrid δ Y)(hXY:X⊆Y):spIsGrid δ X:=fun x hx=>hY x (hXY hx)

theorem spGrid_floor_mul {δ:ℝ}(hδ:0 < δ)(z:ℤ):spFloor δ (δ*(z:ℝ))=z:=by
  unfold spFloor
  rw [mul_comm δ,mul_div_cancel_right₀ _ hδ.ne']
  exact Int.floor_intCast z

theorem spIsGrid_card {δ:ℝ}(hδ:0 < δ){X:Finset ℝ}(hX:spIsGrid δ X):
    spN δ X=X.card:=by
  unfold spN spGrid
  exact_mod_cast Finset.card_image_of_injOn (by
    intro x hx y hy hxy
    obtain ⟨a,rfl⟩:=hX x hx
    obtain ⟨b,rfl⟩:=hX y hy
    rw [spGrid_floor_mul hδ,spGrid_floor_mul hδ] at hxy
    rw [hxy])

theorem spIsGrid_exact {δ:ℝ}(hδ:0 < δ){X:Finset ℝ}(hX:spIsGrid δ X):
    spLift δ (spGrid δ X)=X:=by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨a,rfl⟩:=hX y hy
    rwa [spGrid_floor_mul hδ]
  · intro hx
    obtain ⟨a,rfl⟩:=hX x hx
    refine Finset.mem_image_of_mem (fun z:ℤ=>δ*(z:ℝ)) ?_
    exact Finset.mem_image.mpr ⟨δ*(a:ℝ),hx,spGrid_floor_mul hδ a⟩

theorem spIsGrid_inter {δ:ℝ}{X Y:Finset ℝ}(hX:spIsGrid δ X):spIsGrid δ (X∩Y):=
  spIsGrid_mono hX Finset.inter_subset_left

theorem spIsGrid_add {δ:ℝ}{X Y:Finset ℝ}(hX:spIsGrid δ X)(hY:spIsGrid δ Y):spIsGrid δ (X+Y):=by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hz
  obtain ⟨a,rfl⟩:=hX x hx
  obtain ⟨b,rfl⟩:=hY y hy
  exact ⟨a+b,by push_cast;ring⟩

theorem spIsGrid_axis (δ:ℝ)(y:ℕ)(T:Finset (ℤ × ℤ)):spIsGrid δ (osAxisSet δ y T):=
  spIsGrid_lift δ _

end
end R532
