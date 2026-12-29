module
public import R532.ActualSPCoverMetric
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spN_nonneg (δ:ℝ)(X:Finset ℝ):0 ≤ spN δ X:=by unfold spN;positivity

theorem spN_pos (δ:ℝ){X:Finset ℝ}(hX:X.Nonempty):0<spN δ X:=by
  unfold spN
  exact_mod_cast (hX.image (spFloor δ)).card_pos

theorem spN_mono (δ:ℝ){X Y:Finset ℝ}(hXY:X⊆Y):spN δ X≤ spN δ Y:=by
  unfold spN spGrid
  exact_mod_cast Finset.card_le_card (Finset.image_subset_image hXY)

theorem spN_le_card (δ:ℝ)(X:Finset ℝ):spN δ X≤X.card:=by
  unfold spN spGrid
  exact_mod_cast (Finset.card_image_le (s:=X) (f:=spFloor δ))

def spDil (a:ℝ)(X:Finset ℝ):Finset ℝ:=X.image (fun x=>a*x)
def spNear (δ e:ℝ)(X Y:Finset ℝ):Prop:=∀x∈X,∃y∈Y,|x-y|≤e*δ

theorem spNear_refl (δ:ℝ)(X:Finset ℝ):spNear δ 0 X X:=by
  intro x hx;exact ⟨x,hx,by simp⟩

theorem spNear_trans {δ e f:ℝ}{X Y Z:Finset ℝ}(hXY:spNear δ e X Y)(hYZ:spNear δ f Y Z):
    spNear δ (e+f) X Z:=by
  intro x hx
  obtain ⟨y,hy,h1⟩:=hXY x hx
  obtain ⟨z,hz,h2⟩:=hYZ y hy
  exact ⟨z,hz,by linarith only [abs_sub_le x y z,h1,h2]⟩

theorem spNear_add {δ e f:ℝ}{X Y U V:Finset ℝ}(hXY:spNear δ e X Y)(hUV:spNear δ f U V):
    spNear δ (e+f) (X+U) (Y+V):=by
  intro z hz
  obtain ⟨x,hx,u,hu,rfl⟩:=Finset.mem_add.mp hz
  obtain ⟨y,hy,h1⟩:=hXY x hx
  obtain ⟨v,hv,h2⟩:=hUV u hu
  refine ⟨y+v,Finset.mem_add.mpr ⟨y,hy,v,hv,rfl⟩,?_⟩
  rw [show x+u-(y+v)=x-y+(u-v) by ring]
  linarith only [abs_add_le (x-y) (u-v),h1,h2]

theorem spNear_neg {δ e:ℝ}{X Y:Finset ℝ}(h:spNear δ e X Y):
    spNear δ e (-X) (-Y):=by
  intro x hx
  obtain ⟨z,hz,hzx⟩:=Finset.mem_neg.mp hx
  obtain ⟨y,hy,h1⟩:=h z hz
  refine ⟨-y,Finset.mem_neg.mpr ⟨y,hy,rfl⟩,?_⟩
  rw [←hzx,neg_sub_neg,abs_sub_comm]
  exact h1

theorem spNear_dil {δ e a:ℝ}{X Y:Finset ℝ}(h:spNear δ e X Y):
    spNear δ (|a| *e) (spDil a X) (spDil a Y):=by
  intro x hx
  obtain ⟨z,hz,hzx⟩:=Finset.mem_image.mp hx
  obtain ⟨y,hy,h1⟩:=h z hz
  refine ⟨a*y,Finset.mem_image_of_mem (fun z:ℝ=>a*z) hy,?_⟩
  change a*z=x at hzx
  rw [←hzx,show a*z-a*y=a*(z-y) by ring,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem spNear_grid_bound {δ e:ℝ}(hδ:0<δ)(he:0≤e){X Y:Finset ℝ}
    (hXY:spNear δ e X Y):
    spN δ X ≤ (2*e+3)*spN δ Y:=by
  let I (q:ℤ):Finset ℤ:=(spGrid δ X).filter (fun z=>|(z:ℝ)-(q:ℝ)|≤e+1)
  have hCard (q:ℤ):(I q).card≤2*e+3:=by
    apply (oswInteger_diameter_card (I q) (D:=2*(e+1)) (by linarith) ?_).trans_eq (by ring)
    intro a ha b hb
    have hA:|(a:ℝ)-(q:ℝ)|≤e+1:=(Finset.mem_filter.mp ha).2
    have hB:|(b:ℝ)-(q:ℝ)|≤e+1:=(Finset.mem_filter.mp hb).2
    linarith only [abs_sub_le (a:ℝ) (q:ℝ) (b:ℝ), hA, show |(q:ℝ)-(b:ℝ)|≤e+1 by rwa [abs_sub_comm]]
  have hSub:spGrid δ X ⊆ (spGrid δ Y).biUnion I:=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨y,hy,h⟩:=hXY x hx
    have H:=spFloor_close hδ (show 0≤e*δ by positivity) h
    rw [mul_div_cancel_right₀ e hδ.ne'] at H
    exact Finset.mem_biUnion.mpr ⟨spFloor δ y,Finset.mem_image_of_mem _ hy,Finset.mem_filter.mpr ⟨hz,H⟩⟩
  unfold spN
  have H:((spGrid δ X).card:ℝ) ≤ ∑ q∈spGrid δ Y,((I q).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  exact H.trans ((Finset.sum_le_sum (fun q _=>hCard q)).trans_eq (by simp [mul_comm] <;> ring))

theorem spNear_grid_snap {δ:ℝ}(hδ:0<δ)(X:Finset ℝ):
    spNear δ 1 X ((spGrid δ X).image (fun z:ℤ=>δ*(z:ℝ))):=by
  intro x hx
  refine ⟨δ*spFloor δ x,Finset.mem_image.mpr ⟨spFloor δ x,Finset.mem_image_of_mem _ hx,rfl⟩,?_⟩
  have H:=spFloor_error hδ x
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [H.1,hδ],by nlinarith only [H.2]⟩

theorem spN_dil_upper {δ:ℝ}(hδ:0<δ)(a:ℝ)(X:Finset ℝ):
    spN δ (spDil a X)≤(2*|a|+3)*spN δ X:=by
  let Z:Finset ℝ:=(spGrid δ X).image (fun z:ℤ=>δ*(z:ℝ))
  have H:=spNear_grid_bound hδ (by positivity:0≤|a| *1) (spNear_dil (a:=a) (spNear_grid_snap hδ X))
  rw [mul_one] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    spN δ (spDil a Z)≤(spDil a Z).card:=spN_le_card _ _
    _≤Z.card:=by exact_mod_cast (Finset.card_image_le (s:=Z) (f:=fun x:ℝ=>a*x))
    _≤ spN δ X:=by change (Z.card:ℝ)≤((spGrid δ X).card:ℝ);exact_mod_cast (Finset.card_image_le (s:=spGrid δ X) (f:=fun z:ℤ=>δ*(z:ℝ)))

end
end R532
