module
public import R532.ActualBSGEnergyFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spFloor (δ:ℝ)(x:ℝ):ℤ:=⌊x/δ⌋
def spGrid (δ:ℝ)(X:Finset ℝ):Finset ℤ:=X.image (spFloor δ)
def spN (δ:ℝ)(X:Finset ℝ):ℝ:=(spGrid δ X).card

theorem spFloor_error {δ:ℝ}(hδ:0<δ)(x:ℝ):
    δ*(spFloor δ x:ℝ) ≤ x∧x<δ*((spFloor δ x:ℝ)+1):=by
  have hL:((⌊x/δ⌋:ℤ):ℝ) ≤ x/δ:=Int.floor_le _
  have hU:x/δ<((⌊x/δ⌋:ℤ):ℝ)+1:=Int.lt_floor_add_one _
  exact ⟨by change δ*((⌊x/δ⌋:ℤ):ℝ) ≤ x;linarith only [(le_div_iff₀ hδ).1 hL],
    by change x<δ*(((⌊x/δ⌋:ℤ):ℝ)+1);linarith only [(div_lt_iff₀ hδ).1 hU]⟩

theorem spFloor_mono {δ:ℝ}(hδ:0<δ){x y:ℝ}(h:x ≤ y):spFloor δ x ≤ spFloor δ y:=
  Int.floor_mono (div_le_div_of_nonneg_right h hδ.le)

theorem spFloor_add (δ x y:ℝ):
    spFloor δ (x+y)=spFloor δ x+spFloor δ y∨spFloor δ (x+y)=spFloor δ x+spFloor δ y+1:=by
  unfold spFloor
  rw [add_div]
  have hl:=Int.le_floor_add (x/δ) (y/δ)
  have hu:=Int.le_floor_add_floor (x/δ) (y/δ)
  omega

theorem spFloor_close {δ:ℝ}(hδ:0<δ){x y r:ℝ}(hr:0 ≤ r)(h:|x-y| ≤ r):
    |(spFloor δ x:ℝ)-(spFloor δ y:ℝ)| ≤ r/δ+1:=by
  obtain ⟨h1,h2⟩:=abs_le.mp h
  have hX:=spFloor_error hδ x
  have hY:=spFloor_error hδ y
  have H:|δ*((spFloor δ x:ℝ)-(spFloor δ y:ℝ))|≤r+δ:=abs_le.mpr ⟨by nlinarith only [hX.1,hX.2,hY.1,hY.2,h1,h2],by nlinarith only [hX.1,hX.2,hY.1,hY.2,h1,h2]⟩
  rw [abs_mul,abs_of_pos hδ] at H
  have HH:|(spFloor δ x:ℝ)-(spFloor δ y:ℝ)|≤(r+δ)/δ:=(le_div_iff₀ hδ).2 (by linarith only [H])
  rw [add_div,div_self hδ.ne'] at HH
  exact HH

theorem spGrid_lift (δ:ℝ)(X:Finset ℝ)(U:Finset ℤ)(hU:U ⊆ spGrid δ X):
    spGrid δ (X.filter (fun x=>spFloor δ x∈U))=U:=by
  ext q
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (hU hq)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hq⟩,rfl⟩

/-- Quantized sums differ from sums of quantized inputs by only
one integer cell, with exact arbitrary real inputs. -/
theorem spGrid_add_upper (δ:ℝ)(X Y:Finset ℝ):
    spN δ (X+Y) ≤ 2*((spGrid δ X+spGrid δ Y).card:ℝ):=by
  let U:=spGrid δ X+spGrid δ Y
  have hSub:spGrid δ (X+Y) ⊆ U∪(U.image (fun z=>z+1)):=by
    intro q hq
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨x,hx,y,hy,hxy⟩:=Finset.mem_add.mp hv
    have hU:spFloor δ x+spFloor δ y∈U:=Finset.mem_add.mpr ⟨spFloor δ x,Finset.mem_image_of_mem _ hx,spFloor δ y,Finset.mem_image_of_mem _ hy,rfl⟩
    rw [←hxy]
    rcases spFloor_add δ x y with h|h
    · rw [h];exact Finset.mem_union.mpr (Or.inl hU)
    · rw [h];exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hU,rfl⟩))
  have hC:(spGrid δ (X+Y)).card ≤ 2*U.card:=
    (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by
      have H:=Finset.card_image_le (f:=fun z:ℤ=>z+1) (s:=U);omega))
  dsimp[spN]
  exact_mod_cast hC

theorem spGrid_add_lower (δ:ℝ)(X Y:Finset ℝ):
    ((spGrid δ X+spGrid δ Y).card:ℝ) ≤ 2*spN δ (X+Y):=by
  let U:=spGrid δ X+spGrid δ Y
  let V:=spGrid δ (X+Y)
  have hSub:U ⊆ V∪(V.image (fun z=>z-1)):=by
    intro q hq
    obtain ⟨a,ha,b,hb,hab⟩:=Finset.mem_add.mp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have hV:spFloor δ (x+y)∈V:=Finset.mem_image_of_mem _ (Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩)
    rcases spFloor_add δ x y with h|h
    · exact Finset.mem_union.mpr (Or.inl ((hab ▸ h.symm) ▸ hV))
    · have H:spFloor δ (x+y)-1=q:=by rw [h,←hab];ring
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hV,H⟩))
  have hC:U.card ≤ 2*V.card:=
    (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by
      have H:=Finset.card_image_le (f:=fun z:ℤ=>z-1) (s:=V);omega))
  change (U.card:ℝ)≤2*(V.card:ℝ)
  exact_mod_cast hC

/-- Grid form of the actual BSG theorem for arbitrary finite real
sets and a graph on occupied real grid cells. The chosen subsets
are actual original real inputs; the sumset is actual real
addition, not integer addition masquerading as it. -/
theorem spGrid_restricted_BSG (δ:ℝ)(X Y:Finset ℝ)(E:ℤ → ℤ → Prop)
    (hX:X.Nonempty)(hY:Y.Nonempty){d:ℝ}(hd:0<d)(hd1:d ≤ 1)
    (hDense:d*spN δ X*spN δ Y ≤ bsgEdgeCount (spGrid δ X) (spGrid δ Y) E):
    ∃X' Y':Finset ℝ,X' ⊆ X∧Y' ⊆ Y∧d^2*spN δ X/4 ≤ spN δ X'∧
      d^4*spN δ Y/256 ≤ spN δ Y'∧
      spN δ (X'+Y')*(d^10*spN δ X*spN δ Y/131072) ≤ 
        ((bsgRestrictedSum (spGrid δ X) (spGrid δ Y) E).card:ℝ)^3:=by
  obtain ⟨A,B,hAX,hBY,hAc,hBc,hSum⟩:=bsgRestrictedSum_actual (spGrid δ X) (spGrid δ Y) E
    (hX.image (spFloor δ)) (hY.image (spFloor δ)) hd hd1 hDense
  let X':=X.filter (fun x=>spFloor δ x∈A)
  let Y':=Y.filter (fun y=>spFloor δ y∈B)
  have hA:spGrid δ X'=A:=spGrid_lift δ X A hAX
  have hB:spGrid δ Y'=B:=spGrid_lift δ Y B hBY
  refine ⟨X',Y',Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_⟩
  · simpa only [spN,hA] using hAc
  · simpa only [spN,hB] using hBc
  · have H:=spGrid_add_upper δ X' Y'
    rw [hA,hB] at H
    have hNon:0 ≤ d^10*spN δ X*spN δ Y/131072:=by unfold spN;positivity
    have HH:=mul_le_mul_of_nonneg_right H hNon
    have he:2*((A+B).card:ℝ)*(d^10*spN δ X*spN δ Y/131072)=
      ((A+B).card:ℝ)*(d^10*(spGrid δ X).card*(spGrid δ Y).card/65536):=by unfold spN;ring
    apply (HH.trans_eq he).trans
    let S : Finset ℤ := @Add.add (Finset ℤ) (@Finset.add ℤ (fun a b => Classical.propDecidable (a=b)) _) A B
    have heq : S = A+B := by
      ext z
      change (z∈ @HAdd.hAdd (Finset ℤ) (Finset ℤ) (Finset ℤ)
        (@instHAdd (Finset ℤ) (@Finset.add ℤ (fun a b => Classical.propDecidable (a=b)) _)) A B) ↔ z∈A+B
      rw [@Finset.mem_add ℤ (fun a b => Classical.propDecidable (a=b)),Finset.mem_add]
    change (S.card:ℝ)*(d^10*(spGrid δ X).card*(spGrid δ Y).card/65536)≤_ at hSum
    rw [heq] at hSum
    exact hSum

end
end R532
