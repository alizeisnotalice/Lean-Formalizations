module
public import R532.ActualSPRelativeNC
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spTranslate (a:ℝ)(X:Finset ℝ):Finset ℝ:=X.image (fun x:ℝ=>a+x)

theorem spTranslate_count (a:ℝ)(X:Finset ℝ):(spTranslate a X).card=X.card:=by
  unfold spTranslate
  exact Finset.card_image_of_injective _ (fun x y h=>add_left_cancel h)

theorem spTranslate_nonempty (a:ℝ){X:Finset ℝ}(hX:X.Nonempty):(spTranslate a X).Nonempty:=hX.image _

theorem spTranslate_sum (a:ℝ)(X:Finset ℝ):
    spTranslate a X={a}+X:=by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨a,Finset.mem_singleton_self a,x,hx,rfl⟩
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hz
    have he: x=a:=Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_image_of_mem _ hy

theorem spN_translate (δ a:ℝ)(X:Finset ℝ):
    spN δ (spTranslate a X) ≤ 2*spN δ X:=by
  rw [spTranslate_sum]
  have H:=spN_translate_sum_upper δ {a} X
  simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using H

theorem spRelNC_translate {δ H κ:ℝ}(a:ℝ)(X:Finset ℝ)(hX:spRelNC δ H κ X):
    spRelNC δ H κ (spTranslate a X):=by
  intro r hr z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have hEq: (spTranslate a X).filter (fun y=>|a+x-y| ≤ r)=
    spTranslate a (X.filter (fun y=>|x-y| ≤ r)):=by
    unfold spTranslate
    ext t
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,he⟩
      exact ⟨y,⟨hy,by simpa only [show a+x-(a+y)=x-y by ring] using he⟩,rfl⟩
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,by simpa only [show a+x-(a+y)=x-y by ring] using he⟩
  rw [hEq,spTranslate_count,spTranslate_count]
  exact hX r hr x hx

theorem spTranslate_add_dilate (a c:ℝ)(X:Finset ℝ):
    spTranslate a X+ spDil c (spTranslate a X)=spTranslate ((1+c)*a) (X+ spDil c X):=by
  unfold spTranslate spDil
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨x+c*y,Finset.mem_add.mpr ⟨x,hx,c*y,Finset.mem_image_of_mem _ hy,rfl⟩,by ring⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp ht
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_add.mpr ⟨a+x,Finset.mem_image_of_mem _ hx,c*(a+w),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw),by ring⟩

theorem spDil_zero_nonempty {X:Finset ℝ}(hX:X.Nonempty):spDil 0 X=0:=by
  ext z
  simp only [spDil,Finset.mem_image,zero_mul,Finset.mem_zero]
  constructor
  · rintro ⟨x,hx,rfl⟩;rfl
  · intro hz;obtain ⟨x,hx⟩:=hX;exact ⟨x,hx,hz.symm⟩

end
end R532
