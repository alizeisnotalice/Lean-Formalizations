module
public import R532.ActualABCScaledRobust
public import R532.ActualABCWeakReduction

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology Pointwise
noncomputable section
set_option maxHeartbeats 1200000

def abcPhysical (d:ℝ)(A:Finset ℤ):Finset ℝ:= A.image fun a:ℤ=>d*(a:ℝ)

theorem abcPhysical_card {d:ℝ}(hd:0<d)(A:Finset ℤ): (abcPhysical d A).card=A.card:=by
  unfold abcPhysical
  apply Finset.card_image_of_injective
  intro x y h
  exact_mod_cast (mul_left_cancel₀ hd.ne' h : (x:ℝ)=(y:ℝ))

theorem abcPhysical_sep {d:ℝ}(hd:0<d)(A:Finset ℤ):
    ∀a∈abcPhysical d A,∀b∈abcPhysical d A,a≠b→d≤|a-b|:=by
  intro a ha b hb hne
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
  have hxy:x≠y:=fun h=>hne (by rw[h])
  have hi:1≤|x-y|:=by
    have h0: x-y≠0:=sub_ne_zero.mpr hxy
    have hpos:=abs_pos.mpr h0
    exact Int.add_one_le_of_lt hpos
  have hr:1≤|(x:ℝ)-(y:ℝ)|:=by exact_mod_cast hi
  rw [←mul_sub,abs_mul,abs_of_pos hd]
  simpa using mul_le_mul_of_nonneg_left hr hd.le

/-- True product Frostman count at every dyadic-scale ball; the factor
is relative to the complete original finite product. -/
theorem abc_product_nc {d s t A B:ℝ}(hd:0<d)(hA:0≤A)(hB:0≤B)(X Y:Finset ℤ)
    (hX:abcSlopeNC d s A X (fun x=>d*(x:ℝ)))
    (hY:abcSlopeNC d t B Y (fun y=>d*(y:ℝ))):
    pointNC d (s+t) (A*B) (X×ˢY) := by
  intro p r hr
  let X':=X.filter (fun x:ℤ=>|d*(x:ℝ)-gridX d p|≤r)
  let Y':=Y.filter (fun y:ℤ=>|d*(y:ℝ)-gridY d p|≤r)
  have hEq:(X×ˢY).filter (fun q=>gridDist d p q≤r)=X'×ˢY':=by
    ext q
    rw [Finset.mem_filter,Finset.mem_product,Finset.mem_product]
    change ((q.1∈X ∧ q.2∈Y) ∧ gridDist d p q≤r) ↔ q.1∈X' ∧ q.2∈Y'
    have hD : gridDist d p q≤r ↔ |d*(q.1:ℝ)-gridX d p|≤r ∧ |d*(q.2:ℝ)-gridY d p|≤r := by
      unfold gridDist
      rw [max_le_iff,abs_sub_comm (gridX d p),abs_sub_comm (gridY d p)]
      rfl
    rw [hD]
    rw [show q.1∈X' ↔ q.1∈X ∧ |d*(q.1:ℝ)-gridX d p|≤r from Finset.mem_filter,
      show q.2∈Y' ↔ q.2∈Y ∧ |d*(q.2:ℝ)-gridY d p|≤r from Finset.mem_filter]
    tauto
  rw [hEq,Finset.card_product,Finset.card_product,Nat.cast_mul,Nat.cast_mul,Real.rpow_add (hd.trans_le hr)]
  have h1 : (X'.card:ℝ)≤A*r^s*X.card:=hX _ _ hr
  have h2 : (Y'.card:ℝ)≤B*r^t*Y.card:=hY _ _ hr
  exact (mul_le_mul h1 h2 (by positivity) (by exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (hd.trans_le hr).le s)) (Nat.cast_nonneg _))).trans_eq (by ring)

/-- The one signed product chart used in OS23 Lemma 3.13. The points
(b,c₁) and (b',−c₂) lie on opposite sides of the horizontal axis;
denominator c₁+c₂ is ≥2 without any loss of parameters. -/
abbrev ABCQuad := (ℤ×ℤ)×(ℤ×ℤ)
def abcQuadSlope (d:ℝ)(q:ABCQuad):ℝ:=
  -(d*(q.2.2:ℝ)-d*(q.2.1:ℝ))/(d*(q.1.1:ℝ)+d*(q.1.2:ℝ))

theorem abcQuad_bounds {d:ℝ}(X Y:Finset ℤ)
    (hX:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hY:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2)
    (q:ABCQuad)(hq:q∈(Y×ˢY)×ˢ(X×ˢX)):
    |abcQuadSlope d q|≤1 ∧ 1≤|d*(q.1.1:ℝ)+d*(q.1.2:ℝ)| := by
  obtain ⟨hc,hb⟩:=Finset.mem_product.mp hq
  have hb1:=hX _ (Finset.mem_product.mp hb).1
  have hb2:=hX _ (Finset.mem_product.mp hb).2
  have hc1:=hY _ (Finset.mem_product.mp hc).1
  have hc2:=hY _ (Finset.mem_product.mp hc).2
  have hden:0<d*(q.1.1:ℝ)+d*(q.1.2:ℝ):=by linarith [hc1.1,hc2.1]
  have hnum:|d*(q.2.2:ℝ)-d*(q.2.1:ℝ)|≤1:=abs_le.mpr ⟨by linarith [hb1.2,hb2.1],by linarith [hb1.1,hb2.2]⟩
  constructor
  · unfold abcQuadSlope
    rw [abs_div,abs_neg,abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    linarith [hc1.1,hc2.1]
  · rw [abs_of_pos hden]
    linarith [hc1.1,hc2.1]

/-- Exact image crosswalk to actual physical sums. The diagonal choice
of the same B-point in c₁B+c₂B is sufficient, with no artificial
independence assumption on the chosen points. -/
theorem abcQuad_image_subset {d:ℝ}(X Y':Finset ℤ)(q:ABCQuad)
    (hden: d*(q.1.1:ℝ)+d*(q.1.2:ℝ)≠0):
    ((X×ˢY').image (fun p=>(d*(q.1.1:ℝ)+d*(q.1.2:ℝ))*project d (abcQuadSlope d q) p))
      ⊆ abcDil (d*(q.2.2:ℝ)-d*(q.2.1:ℝ)) (abcPhysical d Y')+
        abcDil (d*(q.1.1:ℝ)) (abcPhysical d X)+abcDil (d*(q.1.2:ℝ)) (abcPhysical d X):=by
  intro z hz
  obtain ⟨⟨x,y⟩,hp,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨hx,hy⟩:=Finset.mem_product.mp hp
  have h1: (d*(q.2.2:ℝ)-d*(q.2.1:ℝ))*(d*(y:ℝ))∈
      abcDil (d*(q.2.2:ℝ)-d*(q.2.1:ℝ)) (abcPhysical d Y') :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)
  have h2: d*(q.1.1:ℝ)*(d*(x:ℝ))∈abcDil (d*(q.1.1:ℝ)) (abcPhysical d X) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  have h3: d*(q.1.2:ℝ)*(d*(x:ℝ))∈abcDil (d*(q.1.2:ℝ)) (abcPhysical d X) :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  refine Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨_,h1,_,h2,rfl⟩,_,h3,?_⟩
  dsimp [abcQuadSlope,project,gridX,gridY]
  let D := d*(q.1.1:ℝ)+d*(q.1.2:ℝ)
  change (d*(q.2.2:ℝ)-d*(q.2.1:ℝ))*(d*(y:ℝ))+d*(q.1.1:ℝ)*(d*(x:ℝ))+d*(q.1.2:ℝ)*(d*(x:ℝ)) = D*(d*(x:ℝ)-(-(d*(q.2.2:ℝ)-d*(q.2.1:ℝ))/D)*(d*(y:ℝ)))
  have hD : D≠0:=hden
  field_simp [hD]
  ring

end
end R532.OS29
