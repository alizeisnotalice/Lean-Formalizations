module
public import R532.ActualOSProductMixedGraph
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def osSlopeRatio (u v w:ℕ):ℝ:=((w:ℝ)-(u:ℝ))/((v:ℝ)-(w:ℝ))
def osSlopeFactor (u v w:ℕ):ℝ:=((v:ℝ)-(u:ℝ))/((v:ℝ)-(w:ℝ))

theorem osSlopeRatio_affine (δ:ℝ)(u v w:ℕ)(hv:v≠w)(p:ℤ × ℤ):
    osProductProj δ u p+osSlopeRatio u v w*osProductProj δ v p=
      osSlopeFactor u v w*osProductProj δ w p:=by
  have hV:(v:ℝ)-(w:ℝ)≠0:=sub_ne_zero.mpr (by exact_mod_cast hv)
  unfold osProductProj osSlopeRatio osSlopeFactor
  field_simp
  ring

theorem osSnap_error {δ:ℝ}(hδ:0 < δ)(x:ℝ):
    |δ*(spFloor δ x:ℝ)-x| ≤ δ:=by
  have H:=spFloor_error hδ x
  exact abs_le.mpr ⟨by nlinarith only [H.2],by linarith only [H.1,hδ]⟩

theorem osMixedPair_sum_near {δ:ℝ}(hδ:0 < δ)(u v w:ℕ)(hv:v≠w)
    (S:Finset (ℤ × ℤ)):
    spNear δ (2+|osSlopeRatio u v w|)
      (spLift δ ((S.image (osMixedPair δ (osSlopeRatio u v w) u v)).image (fun z:ℤ × ℤ=>z.1+z.2)))
      (spDil (osSlopeFactor u v w) (S.image (osProductProj δ w))):=by
  let ll:=osSlopeRatio u v w
  let f:=osSlopeFactor u v w
  intro x hx
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  refine ⟨f*osProductProj δ w p,Finset.mem_image_of_mem (fun t:ℝ=>f*t) (Finset.mem_image_of_mem _ hp),?_⟩
  let A:=osProductProj δ u p
  let B:=osProductProj δ v p
  let a:=δ*(spFloor δ A:ℝ)
  let b:=δ*(spFloor δ B:ℝ)
  let c:=δ*(spFloor δ (ll*b):ℝ)
  have hA:|a-A| ≤ δ:=osSnap_error hδ A
  have hB:|b-B| ≤ δ:=osSnap_error hδ B
  have hC:|c-ll*b| ≤ δ:=osSnap_error hδ (ll*b)
  change |δ*(((osMixedPair δ ll u v p).1+(osMixedPair δ ll u v p).2:ℤ):ℝ)-f*osProductProj δ w p| ≤ (2+|ll|)*δ
  rw [Int.cast_add,mul_add,←osSlopeRatio_affine δ u v w hv p]
  change |a+c-(A+ll*B)| ≤ (2+|ll|)*δ
  rw [show a+c-(A+ll*B)=(a-A)+(c-ll*b)+ll*(b-B) by ring]
  have H:=abs_add_le (a-A+(c-ll*b)) (ll*(b-B))
  rw [abs_mul] at H
  have H2:=mul_le_mul_of_nonneg_left hB (abs_nonneg ll)
  linarith only [H,H2,hA,hC,abs_add_le (a-A) (c-ll*b)]

theorem osMixedPair_restricted_count {δ:ℝ}(hδ:0 < δ)(u v w:ℕ)(hv:v≠w)
    (U V W S:Finset (ℤ × ℤ))(hU:S⊆U)(hV:S⊆V)(hW:S⊆W):
    ((bsgRestrictedSum (spGrid δ (osAxisSet δ u U))
        (spGrid δ (spDil (osSlopeRatio u v w) (osAxisSet δ v V)))
          (fun a b=>(a,b)∈S.image (osMixedPair δ (osSlopeRatio u v w) u v))).card:ℝ) ≤ 
      (7+2*|osSlopeRatio u v w|)*(2*|osSlopeFactor u v w|+3)*
        spN δ (W.image (osProductProj δ w)):=by
  rw [osMixedPair_restricted_eq hδ u v U V S hU hV]
  rw [←spLift_count hδ]
  have H:=spNear_grid_bound hδ (by positivity:0 ≤ 2+|osSlopeRatio u v w|)
    (osMixedPair_sum_near hδ u v w hv S)
  apply H.trans
  have H2:= (spN_dil_upper hδ (osSlopeFactor u v w) (S.image (osProductProj δ w))).trans
    (mul_le_mul_of_nonneg_left (spN_mono δ (Finset.image_subset_image hW)) (by positivity))
  calc
    _ ≤ (2*(2+|osSlopeRatio u v w|)+3)*((2*|osSlopeFactor u v w|+3)*spN δ (W.image (osProductProj δ w))):=
      mul_le_mul_of_nonneg_left H2 (by positivity)
    _=_:=by ring

end
end R532
