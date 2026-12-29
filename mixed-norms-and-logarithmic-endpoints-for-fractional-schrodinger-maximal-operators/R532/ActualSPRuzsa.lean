module
public import R532.ActualSPGridAlgebra
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spLift (δ:ℝ)(U:Finset ℤ):Finset ℝ:=U.image (fun z:ℤ=>δ*(z:ℝ))

theorem spLift_add (δ:ℝ)(U V:Finset ℤ):spLift δ (U+V)=spLift δ U+spLift δ V:=by
  ext a
  constructor
  · intro ha
    obtain ⟨z,hz,hza⟩:=Finset.mem_image.mp ha
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp hz
    refine Finset.mem_add.mpr ⟨δ*x,Finset.mem_image_of_mem _ hx,δ*y,Finset.mem_image_of_mem _ hy,?_⟩
    change δ*(z:ℝ)=a at hza
    rw [←hza,←hxy,Int.cast_add];ring
  · intro ha
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp ha
    obtain ⟨u,hu,hux⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,hvy⟩:=Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨u+v,Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,?_⟩
    change δ*((u+v:ℤ):ℝ)=a
    change δ*(u:ℝ)=x at hux
    change δ*(v:ℝ)=y at hvy
    rw [←hxy,←hux,←hvy,Int.cast_add];ring

theorem spLift_neg (δ:ℝ)(U:Finset ℤ):spLift δ (-U)= -(spLift δ U):=by
  ext a
  constructor
  · intro ha
    obtain ⟨z,hz,hza⟩:=Finset.mem_image.mp ha
    obtain ⟨u,hu,huz⟩:=Finset.mem_neg.mp hz
    refine Finset.mem_neg.mpr ⟨δ*u,Finset.mem_image_of_mem _ hu,?_⟩
    change δ*(z:ℝ)=a at hza
    rw [←hza,←huz,Int.cast_neg];ring
  · intro ha
    obtain ⟨z,hz,hza⟩:=Finset.mem_neg.mp ha
    obtain ⟨u,hu,huz⟩:=Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨-u,Finset.mem_neg.mpr ⟨u,hu,rfl⟩,?_⟩
    change δ*((-u:ℤ):ℝ)=a
    change δ*(u:ℝ)=z at huz
    rw [←hza,←huz,Int.cast_neg];ring

theorem spLift_zero (δ:ℝ):spLift δ (0:Finset ℤ)=0:=by simp [spLift,←Finset.singleton_zero]

theorem spLift_nsmul (δ:ℝ)(k:ℕ)(U:Finset ℤ):spLift δ (k • U)=k • spLift δ U:=by
  induction k with
  |zero=>simp [spLift_zero]
  |succ k ih=>rw [succ_nsmul,succ_nsmul,spLift_add,ih]

theorem spNear_nsmul {δ e:ℝ}{X Y:Finset ℝ}(h:spNear δ e X Y)(k:ℕ):
    spNear δ (k*e) (k • X) (k • Y):=by
  induction k with
  |zero=>simpa using spNear_refl δ (0:Finset ℝ)
  |succ k ih=>
    rw [succ_nsmul,succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact spNear_add ih h

theorem spNear_grid_snap_reverse {δ:ℝ}(hδ:0<δ)(X:Finset ℝ):
    spNear δ 1 (spLift δ (spGrid δ X)) X:=by
  intro z hz
  obtain ⟨a,ha,haz⟩:=Finset.mem_image.mp hz
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  refine ⟨x,hx,?_⟩
  change δ*(a:ℝ)=z at haz
  rw [←haz,←hxa,one_mul,abs_sub_comm]
  have H:=spFloor_error hδ x
  exact abs_le.mpr ⟨by linarith only [H.1,hδ],by nlinarith only [H.2]⟩

theorem spNear_of_subset {δ e:ℝ}{X Y U V:Finset ℝ}(hX:X⊆Y)(hV:U⊆V)
    (h:spNear δ e Y U):spNear δ e X V:=by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=h x (hX hx)
  exact ⟨y,hV hy,hxy⟩

/-- Actual real covering by at most 2K translates of the true
difference set of Y, at precision three physical grid cells. -/
theorem spRuzsa_cover {δ K:ℝ}(hδ:0<δ)(X Y:Finset ℝ)(hY:Y.Nonempty)
    (hK:spN δ (X+Y)≤ K*spN δ Y):
    ∃T:Finset ℝ,(T.card:ℝ)≤2*K∧spNear δ 3 X (T+(Y+(-Y))):=by
  let U:=spGrid δ X
  let V:=spGrid δ Y
  have hSum:((U+V).card:ℝ)≤(2*K)*(V.card:ℝ):=by
    have H:=spGrid_add_lower δ X Y
    change ((U+V).card:ℝ)≤2*spN δ (X+Y) at H
    change spN δ (X+Y)≤K*(V.card:ℝ) at hK
    linarith only [H,hK]
  obtain ⟨A,hAU,hAc,hCover⟩:=Finset.ruzsa_covering_add (A:=U) (B:=V) (hY.image (spFloor δ)) hSum
  let T:=spLift δ A
  refine ⟨T,?_,?_⟩
  · have H:(T.card:ℝ)≤A.card:=by change ((spLift δ A).card:ℝ)≤A.card;exact_mod_cast (Finset.card_image_le (s:=A) (f:=fun z:ℤ=>δ*(z:ℝ)))
    exact H.trans hAc
  · intro x hx
    have hxU:spFloor δ x∈U:=Finset.mem_image_of_mem _ hx
    have hxCov:=hCover hxU
    rw [sub_eq_add_neg] at hxCov
    obtain ⟨a,ha,z,hz,hez⟩:=Finset.mem_add.mp hxCov
    obtain ⟨b,hb,v,hv,hev⟩:=Finset.mem_add.mp hz
    obtain ⟨c,hc,hcv⟩:=Finset.mem_neg.mp hv
    obtain ⟨y,hy,hyb⟩:=Finset.mem_image.mp hb
    obtain ⟨w,hw,hwc⟩:=Finset.mem_image.mp hc
    refine ⟨δ*a+(y+(-w)),Finset.mem_add.mpr ⟨δ*a,Finset.mem_image_of_mem _ ha,y+(-w),Finset.mem_add.mpr ⟨y,hy,-w,Finset.mem_neg.mpr ⟨w,hw,rfl⟩,rfl⟩,rfl⟩,?_⟩
    have hxE:=spFloor_error hδ x
    have hyE:=spFloor_error hδ y
    have hwE:=spFloor_error hδ w
    have hEq:(spFloor δ x:ℝ)=(a:ℝ)+(spFloor δ y:ℝ)-(spFloor δ w:ℝ):=by
      exact_mod_cast (show spFloor δ x=a+spFloor δ y-spFloor δ w by omega)
    have hEq':δ*(spFloor δ x:ℝ)=δ*(a:ℝ)+δ*(spFloor δ y:ℝ)-δ*(spFloor δ w:ℝ):=by rw [hEq];ring
    exact abs_le.mpr ⟨by linarith only [hxE.1,hxE.2,hyE.1,hyE.2,hwE.1,hwE.2,hEq',hδ],by nlinarith only [hxE.1,hxE.2,hyE.1,hyE.2,hwE.1,hwE.2,hEq',hδ]⟩

end
end R532
