module
public import R532.ActualSPBourgainCore
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spPhysicalGrid (δ:ℝ)(A:Finset ℕ):Finset ℝ:= A.image (fun a:ℕ=>δ*(a:ℝ))

theorem spPhysicalGrid_nonempty (δ:ℝ){A:Finset ℕ}(hA:A.Nonempty):
    (spPhysicalGrid δ A).Nonempty:=by
  unfold spPhysicalGrid
  exact hA.image (fun a:ℕ=>δ*(a:ℝ))

theorem spPhysicalGrid_grid {δ:ℝ}(hδ:0 < δ)(A:Finset ℕ):
    spGrid δ (spPhysicalGrid δ A)=A.image Int.ofNat:=by
  classical
  unfold spGrid spPhysicalGrid
  rw [Finset.image_image]
  apply Finset.image_congr
  intro a ha
  show ⌊δ*(a:ℝ)/δ⌋=(a:ℤ)
  rw [mul_comm δ, mul_div_cancel_right₀ _ hδ.ne']
  exact Int.floor_natCast a

theorem spPhysicalGrid_count {δ:ℝ}(hδ:0 < δ)(A:Finset ℕ):
    spN δ (spPhysicalGrid δ A)=A.card:=by
  rw [spN,spPhysicalGrid_grid hδ,Finset.card_image_of_injective _ Int.ofNat_injective]

theorem spPhysicalGrid_add (δ:ℝ)(A B:Finset ℕ):
    spPhysicalGrid δ A + spPhysicalGrid δ B= spPhysicalGrid δ (A+B):=by
  unfold spPhysicalGrid
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp hz
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨a+b,Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩
    rw [Nat.cast_add,mul_add]
    exact hxy
  · intro hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hp
    refine Finset.mem_add.mpr ⟨δ*a,Finset.mem_image_of_mem (fun a:ℕ=>δ*(a:ℝ)) ha,δ*b,Finset.mem_image_of_mem (fun b:ℕ=>δ*(b:ℝ)) hb,?_⟩
    push_cast
    ring

theorem spPhysicalGrid_projected {δ:ℝ}(hδ:0 < δ)(c:ℝ)(A B:Finset ℕ):
    spGrid δ (spPhysicalGrid δ A + spDil c (spPhysicalGrid δ B))=spProjectedCells c A B:=by
  have hf(a b:ℕ):spFloor δ (δ*a+c*(δ*b))=⌊(a:ℝ)+c*(b:ℝ)⌋:=by
    unfold spFloor
    congr 1
    field_simp <;> ring
  unfold spPhysicalGrid spGrid spDil
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,hz⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp ht
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
    exact (hf a b).symm.trans hz
  · intro hz
    obtain ⟨a,ha,b,hb,hz⟩:=spProjectedCells_witness hz
    refine Finset.mem_image.mpr ⟨δ*a+c*(δ*b),?_,(hf a b).trans hz⟩
    exact Finset.mem_add.mpr ⟨δ*a,Finset.mem_image_of_mem (fun a:ℕ=>δ*(a:ℝ)) ha,c*(δ*b),Finset.mem_image_of_mem _ (Finset.mem_image_of_mem (fun b:ℕ=>δ*(b:ℝ)) hb),rfl⟩

theorem spPhysicalGrid_projected_count {δ:ℝ}(hδ:0 < δ)(c:ℝ)(A B:Finset ℕ):
    spN δ (spPhysicalGrid δ A + spDil c (spPhysicalGrid δ B))=
      (spProjectedCells c A B).card:=by rw [spN,spPhysicalGrid_projected hδ]

theorem spDil_normalize {v c:ℝ}(hv:0 < v)(X:Finset ℝ):
    spDil v⁻¹ (spDil v X + spDil (v*c) X)=X + spDil c X:=by
  ext z
  constructor
  · intro hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hw
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    refine Finset.mem_add.mpr ⟨a,ha,c*b,Finset.mem_image_of_mem _ hb,?_⟩
    change a+c*b=v⁻¹*(v*a+(v*c)*b)
    field_simp <;> ring
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨v*x+(v*c)*b,?_,?_⟩
    · exact Finset.mem_add.mpr ⟨v*x,Finset.mem_image_of_mem _ hx,(v*c)*b,Finset.mem_image_of_mem _ hb,rfl⟩
    · change v⁻¹*(v*x+(v*c)*b)=x+c*b
      field_simp <;> ring

theorem spNormalizedFourSlope {δ K v:ℝ}(hδ:0 < δ)(hK:0 ≤ K)(hv:0 < v)(hv1:v ≤ 1)
    (X:Finset ℝ)(hX:X.Nonempty)(hD:spN δ (X+X) ≤ K*spN δ X)
    (a b c d:ℝ)(hV:v=a-b)
    (ha:spGood δ K X a)(hb:spGood δ K X b)(hc:spGood δ K X c)(hd:spGood δ K X d):
    spN δ (X+spDil ((c-d)/v) X) ≤ (5130/v)*(2*K)^12*spN δ X:=by
  have hC:v*((c-d)/v)=c-d:=by field_simp
  have H:=spN_dil_upper hδ v⁻¹ (spDil v X+spDil (c-d) X)
  rw [← hC,spDil_normalize hv] at H
  rw [hC,abs_of_pos (inv_pos.mpr hv)] at H
  have hv' : 1 ≤ v⁻¹:=by
    rw [←one_div]
    exact (le_div_iff₀ hv).2 (by simpa using hv1)
  have hF:=spFourSlope_upper hδ hK X hX hD a b c d ha hb hc hd
  rw [← hV] at hF
  calc
    _ ≤ (2*v⁻¹+3)*spN δ (spDil v X+spDil (c-d) X):=H
    _ ≤ (5*v⁻¹)*((1026:ℝ)*(2*K)^12*spN δ X):=
      mul_le_mul (by linarith) hF (spN_nonneg _ _) (by positivity)
    _ = _ := by ring

end
end R532
