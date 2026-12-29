module
public import R532.ActualSPDilate
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def osAxisSet (δ:ℝ)(y:ℕ)(A:Finset (ℤ × ℤ)):Finset ℝ :=
  spLift δ (A.image (spFloor δ ∘ osProductProj δ y))

def osMixedPair (δ ll:ℝ)(u v:ℕ)(p:ℤ × ℤ):ℤ × ℤ :=
  (spFloor δ (osProductProj δ u p),
    spFloor δ (ll*(δ*(spFloor δ (osProductProj δ v p):ℝ))))

theorem osSameCell_bound {δ:ℝ}(hδ:0 < δ){x y:ℝ}(h:spFloor δ x=spFloor δ y):
    |x-y| ≤ δ:=by
  have H:=spSameFloor_dist (show ⌊x/δ⌋=⌊y/δ⌋ from h)
  have HH: |(x-y)/δ| ≤ 1:=by simpa only [sub_div] using H
  rw [abs_div,abs_of_pos hδ] at HH
  exact (div_le_iff₀ hδ).1 HH |>.trans_eq (one_mul _)

theorem osMixedPair_close {δ ll:ℝ}(hδ:0 < δ)(hll:ll≠0)(u v:ℕ)(p q:ℤ × ℤ)
    (h:osMixedPair δ ll u v p=osMixedPair δ ll u v q):
    |osProductProj δ u p-osProductProj δ u q| ≤ (2+|ll⁻¹|)*δ ∧
    |osProductProj δ v p-osProductProj δ v q| ≤ (2+|ll⁻¹|)*δ:=by
  have h1:=osSameCell_bound hδ (congrArg Prod.fst h)
  have h2:=osSameCell_bound hδ (congrArg Prod.snd h)
  let a:=osProductProj δ v p
  let b:=osProductProj δ v q
  let z:=δ*(spFloor δ a:ℝ)
  let t:=δ*(spFloor δ b:ℝ)
  change |ll*z-ll*t| ≤ δ at h2
  rw [←mul_sub,abs_mul] at h2
  have hllp:0 < |ll|:=abs_pos.mpr hll
  have hzt:|z-t| ≤ δ*|ll⁻¹|:=by
    rw [abs_inv,←div_eq_mul_inv]
    exact (le_div_iff₀ hllp).2 (by linarith only [h2])
  have hza:|a-z| ≤ δ:=by
    have H:=spFloor_error hδ a
    rw [mul_add,mul_one] at H
    change z ≤ a∧a < z+δ at H
    exact abs_le.mpr ⟨by linarith only [H.1,hδ],by linarith only [H.2]⟩
  have htb:|t-b| ≤ δ:=by
    have H:=spFloor_error hδ b
    rw [mul_add,mul_one] at H
    change t ≤ b∧b < t+δ at H
    exact abs_le.mpr ⟨by linarith only [H.2],by linarith only [H.1,hδ]⟩
  exact ⟨h1.trans (by nlinarith only [hδ,abs_nonneg ll⁻¹,mul_nonneg hδ.le (abs_nonneg ll⁻¹)]),
    by change |a-b| ≤ _;nlinarith only [hza,htb,hzt,abs_sub_le a z b,abs_sub_le z t b]⟩

theorem osAxisSet_grid {δ:ℝ}(hδ:0 < δ)(y:ℕ)(A:Finset (ℤ × ℤ)):
    spGrid δ (osAxisSet δ y A)=A.image (spFloor δ ∘ osProductProj δ y):=spLift_grid hδ _

theorem osAxisSet_witness (δ:ℝ)(y:ℕ)(A:Finset (ℤ × ℤ)){p:ℤ × ℤ}(hp:p∈A):
    δ*(spFloor δ (osProductProj δ y p):ℝ)∈osAxisSet δ y A:=
  Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)

theorem osMixedPair_support {δ ll:ℝ}(hδ:0 < δ)(u v:ℕ)
    (U V S:Finset (ℤ × ℤ))(hU:S⊆U)(hV:S⊆V):
    S.image (osMixedPair δ ll u v)⊆
      (spGrid δ (osAxisSet δ u U)) ×ˢ
        (spGrid δ (spDil ll (osAxisSet δ v V))):=by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  apply Finset.mem_product.mpr
  constructor
  · rw [osAxisSet_grid hδ]
    exact Finset.mem_image_of_mem _ (hU hp)
  · exact Finset.mem_image_of_mem (spFloor δ) (Finset.mem_image_of_mem (fun x:ℝ=>ll*x) (osAxisSet_witness δ v V (hV hp)))

theorem osMixedPair_edge_count {δ ll:ℝ}(hδ:0 < δ)(u v:ℕ)
    (U V S:Finset (ℤ × ℤ))(hU:S⊆U)(hV:S⊆V):
    bsgEdgeCount (spGrid δ (osAxisSet δ u U)) (spGrid δ (spDil ll (osAxisSet δ v V)))
      (fun a b=>(a,b)∈S.image (osMixedPair δ ll u v))=((S.image (osMixedPair δ ll u v)).card:ℝ):=by
  let A:=spGrid δ (osAxisSet δ u U)
  let B:=spGrid δ (spDil ll (osAxisSet δ v V))
  let H:=S.image (osMixedPair δ ll u v)
  have hS:H⊆A ×ˢ B:=osMixedPair_support hδ u v U V S hU hV
  rw [bsgEdgeCount_card]
  have hEq:(A ×ˢ B).filter (fun z=>(z.1,z.2)∈H)=H:=by
    ext z
    rcases z with ⟨a,b⟩
    simp only [Finset.mem_filter] 
    exact ⟨And.right,fun hz=>⟨hS hz,hz⟩⟩
  apply congrArg (fun Z:Finset (ℤ × ℤ)=>(Z.card:ℝ))
  ext p
  rcases p with ⟨a,b⟩
  simp only [Finset.mem_filter]
  exact ⟨And.right,fun hp=>⟨hS hp,hp⟩⟩

theorem osMixedPair_restricted_eq {δ ll:ℝ}(hδ:0 < δ)(u v:ℕ)
    (U V S:Finset (ℤ × ℤ))(hU:S⊆U)(hV:S⊆V):
    bsgRestrictedSum (spGrid δ (osAxisSet δ u U)) (spGrid δ (spDil ll (osAxisSet δ v V)))
      (fun a b=>(a,b)∈S.image (osMixedPair δ ll u v))=
      (S.image (osMixedPair δ ll u v)).image (fun z:ℤ × ℤ=>z.1+z.2):=by
  let A:=spGrid δ (osAxisSet δ u U)
  let B:=spGrid δ (spDil ll (osAxisSet δ v V))
  let H:=S.image (osMixedPair δ ll u v)
  have hS:H⊆A ×ˢ B:=osMixedPair_support hδ u v U V S hU hV
  have hEq:(A ×ˢ B).filter (fun z=>(z.1,z.2)∈H)=H:=by
    ext z
    rcases z with ⟨a,b⟩
    simp only [Finset.mem_filter] 
    exact ⟨And.right,fun hz=>⟨hS hz,hz⟩⟩
  unfold bsgRestrictedSum
  ext z
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨p,⟨hp,hp'⟩,he⟩
    rcases p with ⟨a,b⟩
    exact ⟨(a,b),hp',he⟩
  · rintro ⟨p,hp,he⟩
    rcases p with ⟨a,b⟩
    exact ⟨(a,b),⟨hS (Finset.mem_image.mpr hp),hp⟩,he⟩

end
end R532
