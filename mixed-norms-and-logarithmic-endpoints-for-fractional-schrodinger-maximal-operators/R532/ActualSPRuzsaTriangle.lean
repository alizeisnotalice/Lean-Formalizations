module
public import R532.ActualOSProductConfig
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spFloor_sub (δ x y:ℝ):
    spFloor δ (x-y)=spFloor δ x-spFloor δ y ∨
      spFloor δ (x-y)=spFloor δ x-spFloor δ y-1:=by
  unfold spFloor
  rw [sub_div]
  have hx:=Int.floor_le (x/δ)
  have hx':=Int.lt_floor_add_one (x/δ)
  have hy:=Int.floor_le (y/δ)
  have hy':=Int.lt_floor_add_one (y/δ)
  have hz:=Int.floor_le ((x-y)/δ)
  have hz':=Int.lt_floor_add_one ((x-y)/δ)
  rw [sub_div] at hz hz'
  have H1: ((⌊x/δ⌋:ℤ):ℝ)-((⌊y/δ⌋:ℤ):ℝ)-1  <  x/δ-y/δ:=by linarith
  have H2: x/δ-y/δ  <  ((⌊x/δ⌋:ℤ):ℝ)-((⌊y/δ⌋:ℤ):ℝ)+1:=by linarith
  have H3 : (⌊x/δ⌋:ℤ)-⌊y/δ⌋  ≤  ⌊x/δ-y/δ⌋+1:=by
    have H: ((⌊x/δ⌋:ℤ):ℝ)-((⌊y/δ⌋:ℤ):ℝ) < ((⌊x/δ-y/δ⌋:ℤ):ℝ)+2:=by linarith only [H1,hz']
    have HH:(⌊x/δ⌋:ℤ)-⌊y/δ⌋ < ⌊x/δ-y/δ⌋+2:=by exact_mod_cast H
    omega
  have H4 : (⌊x/δ-y/δ⌋:ℤ) ≤ ⌊x/δ⌋-⌊y/δ⌋:=by
    have H: ((⌊x/δ-y/δ⌋:ℤ):ℝ) < ((⌊x/δ⌋:ℤ):ℝ)-((⌊y/δ⌋:ℤ):ℝ)+1:=hz.trans_lt H2
    have HH:(⌊x/δ-y/δ⌋:ℤ) < ⌊x/δ⌋-⌊y/δ⌋+1:=by exact_mod_cast H
    omega
  omega

theorem spGrid_sub_upper (δ:ℝ)(X Y:Finset ℝ):
    spN δ (X-Y)  ≤  2*((spGrid δ X-spGrid δ Y).card:ℝ):=by
  let U:=spGrid δ X-spGrid δ Y
  have hSub:spGrid δ (X-Y) ⊆ U∪(U.image (fun z=>z-1)):=by
    intro q hq
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_sub.mp hv
    have hU:spFloor δ x-spFloor δ y∈U:=Finset.mem_sub.mpr ⟨spFloor δ x,Finset.mem_image_of_mem _ hx,spFloor δ y,Finset.mem_image_of_mem _ hy,rfl⟩
    rw [←hxy]
    rcases spFloor_sub δ x y with h|h
    · rw [h];exact Finset.mem_union.mpr (Or.inl hU)
    · rw [h];exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hU,rfl⟩))
  have hC:(spGrid δ (X-Y)).card  ≤  2*U.card:=
    (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by
      have H:=Finset.card_image_le (f:=fun z:ℤ=>z-1) (s:=U);omega))
  dsimp[spN]
  exact_mod_cast hC

theorem spGrid_sub_lower (δ:ℝ)(X Y:Finset ℝ):
    ((spGrid δ X-spGrid δ Y).card:ℝ)  ≤  2*spN δ (X-Y):=by
  let U:=spGrid δ X-spGrid δ Y
  let V:=spGrid δ (X-Y)
  have hSub:U ⊆ V∪(V.image (fun z=>z+1)):=by
    intro q hq
    obtain ⟨a,ha,b,hb,hab⟩:=Finset.mem_sub.mp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have hV:spFloor δ (x-y)∈V:=Finset.mem_image_of_mem _ (Finset.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩)
    rcases spFloor_sub δ x y with h|h
    · exact Finset.mem_union.mpr (Or.inl ((hab ▸ h.symm) ▸ hV))
    · have H:spFloor δ (x-y)+1=q:=by rw [h,←hab];ring
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hV,H⟩))
  have hC:U.card  ≤  2*V.card:=
    (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by
      have H:=Finset.card_image_le (f:=fun z:ℤ=>z+1) (s:=V);omega))
  change (U.card:ℝ) ≤ 2*(V.card:ℝ)
  exact_mod_cast hC


theorem spN_triangle_sub (δ:ℝ)(X Y Z:Finset ℝ):
    spN δ (X-Z)*spN δ Y  ≤  8*spN δ (X-Y)*spN δ (Z-Y):=by
  have H := Finset.ruzsa_triangle_inequality_sub_sub_sub (spGrid δ X) (spGrid δ Y) (spGrid δ Z)
  have H' : ((spGrid δ X-spGrid δ Z).card:ℝ)*spN δ Y  ≤ 
    ((spGrid δ X-spGrid δ Y).card:ℝ)*((spGrid δ Z-spGrid δ Y).card:ℝ):=by
    unfold spN
    exact_mod_cast H
  calc
    _  ≤  (2*((spGrid δ X-spGrid δ Z).card:ℝ))*spN δ Y:=
      mul_le_mul_of_nonneg_right (spGrid_sub_upper δ X Z) (spN_nonneg _ _)
    _ = 2*(((spGrid δ X-spGrid δ Z).card:ℝ)*spN δ Y):=by ring
    _  ≤  2*(((spGrid δ X-spGrid δ Y).card:ℝ)*((spGrid δ Z-spGrid δ Y).card:ℝ)):=
      mul_le_mul_of_nonneg_left H' (by norm_num)
    _  ≤  2*((2*spN δ (X-Y))*(2*spN δ (Z-Y))):=by gcongr <;> first | apply spGrid_sub_lower | exact mul_nonneg (by norm_num) (spN_nonneg _ _)
    _ = _ := by ring

theorem spN_triangle_add (δ:ℝ)(X Y Z:Finset ℝ):
    spN δ (X+Z)*spN δ Y  ≤  8*spN δ (X+Y)*spN δ (Y+Z):=by
  have H := Finset.ruzsa_triangle_inequality_add_add_add (spGrid δ X) (spGrid δ Y) (spGrid δ Z)
  have H' : ((spGrid δ X+spGrid δ Z).card:ℝ)*spN δ Y  ≤ 
    ((spGrid δ X+spGrid δ Y).card:ℝ)*((spGrid δ Y+spGrid δ Z).card:ℝ):=by
    unfold spN
    exact_mod_cast H
  calc
    _  ≤  (2*((spGrid δ X+spGrid δ Z).card:ℝ))*spN δ Y:=
      mul_le_mul_of_nonneg_right (spGrid_add_upper δ X Z) (spN_nonneg _ _)
    _ = 2*(((spGrid δ X+spGrid δ Z).card:ℝ)*spN δ Y):=by ring
    _  ≤  2*(((spGrid δ X+spGrid δ Y).card:ℝ)*((spGrid δ Y+spGrid δ Z).card:ℝ)):=
      mul_le_mul_of_nonneg_left H' (by norm_num)
    _  ≤  2*((2*spN δ (X+Y))*(2*spN δ (Y+Z))):=by gcongr <;> first | apply spGrid_add_lower | exact mul_nonneg (by norm_num) (spN_nonneg _ _)
    _ = _ := by ring

theorem spN_triangle_add_sub (δ:ℝ)(X Y Z:Finset ℝ):
    spN δ (X+Z)*spN δ Y  ≤  8*spN δ (X-Y)*spN δ (Y-Z):=by
  have H := Finset.ruzsa_triangle_inequality_add_sub_sub (spGrid δ X) (spGrid δ Y) (spGrid δ Z)
  have H' : ((spGrid δ X+spGrid δ Z).card:ℝ)*spN δ Y  ≤ 
    ((spGrid δ X-spGrid δ Y).card:ℝ)*((spGrid δ Y-spGrid δ Z).card:ℝ):=by
    unfold spN
    exact_mod_cast H
  calc
    _  ≤  (2*((spGrid δ X+spGrid δ Z).card:ℝ))*spN δ Y:=
      mul_le_mul_of_nonneg_right (spGrid_add_upper δ X Z) (spN_nonneg _ _)
    _ = 2*(((spGrid δ X+spGrid δ Z).card:ℝ)*spN δ Y):=by ring
    _  ≤  2*(((spGrid δ X-spGrid δ Y).card:ℝ)*((spGrid δ Y-spGrid δ Z).card:ℝ)):=
      mul_le_mul_of_nonneg_left H' (by norm_num)
    _  ≤  2*((2*spN δ (X-Y))*(2*spN δ (Y-Z))):=by gcongr <;> first | apply spGrid_sub_lower | exact mul_nonneg (by norm_num) (spN_nonneg _ _)
    _ = _ := by ring

theorem spN_neg_upper (δ:ℝ)(X:Finset ℝ):
    spN δ (-X)  ≤  2*spN δ X:=by
  have H:=spGrid_sub_upper δ ({0}:Finset ℝ) X
  have h : spGrid δ ({0}:Finset ℝ)={0}:=by simp [spGrid,spFloor]
  change spGrid δ (0:Finset ℝ)=(0:Finset ℤ) at h
  change spN δ ((0:Finset ℝ)-X) ≤ 2*((spGrid δ (0:Finset ℝ)-spGrid δ X).card:ℝ) at H
  rw [h] at H
  have he:(0:Finset ℤ)-spGrid δ X= -(spGrid δ X):=zero_sub _
  rw [he,Finset.card_neg] at H
  simpa only [zero_sub,spN] using H

theorem spN_sub_comm_upper (δ:ℝ)(X Y:Finset ℝ):
    spN δ (X-Y)  ≤  2*spN δ (Y-X):=by
  have H:=spN_neg_upper δ (Y-X)
  rwa [neg_sub] at H

end
end R532
