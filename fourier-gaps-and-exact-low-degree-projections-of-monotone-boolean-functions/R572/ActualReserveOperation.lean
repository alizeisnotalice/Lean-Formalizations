module
public import R572.ActualReserveParameters
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def selectedReservePoints {n d:ℕ} (U:Finset (ReserveOperation n d)):Finset (ReservePoint n d):=
  U.sigma (fun _=>Finset.univ)

theorem selectedReservePoints_mem {n d:ℕ} (U:Finset (ReserveOperation n d)) (z:ReservePoint n d) :
    z∈selectedReservePoints U↔z.1∈U := by simp [selectedReservePoints,Finset.mem_sigma]

def ReserveSystem.selectedVertices {n d:ℕ} (D:ReserveSystem n d) (U:Finset (ReserveOperation n d)):Finset (Cube n):=
  (selectedReservePoints U).image D.vertex

theorem ReserveSystem.selectedVertices_subset {n d:ℕ} (D:ReserveSystem n d) (U:Finset (ReserveOperation n d)) :
    D.selectedVertices U⊆D.points := by
  intro x hx
  obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩

def ReserveSystem.flipSelected {n d:ℕ} (D:ReserveSystem n d) (f:BoolFunction n)
    (U:Finset (ReserveOperation n d)) (x:Cube n):Bool :=
  if x∈D.selectedVertices U then !(f x) else f x

theorem ReserveSystem.flipSelected_outside {n d:ℕ} (D:ReserveSystem n d) (f:BoolFunction n)
    (U:Finset (ReserveOperation n d)) {x:Cube n} (hx:x∉D.points) : D.flipSelected f U x=f x := by
  simp [ReserveSystem.flipSelected,show x∉D.selectedVertices U from fun h=>hx (D.selectedVertices_subset U h)]

theorem boolVal_injective : Function.Injective boolVal := by
  intro x y h
  cases x <;> cases y <;> simp_all [boolVal]

theorem ReserveSystem.flipSelected_at {n d:ℕ} (D:ReserveSystem n d) (f:BoolFunction n)
    (hp:∀x∈D.points,f x=D.preset x) (U:Finset (ReserveOperation n d)) {z:ReservePoint n d} (hz:z∈selectedReservePoints U) :
    boolReal (D.flipSelected f U) (D.vertex z)-boolReal f (D.vertex z)=ReserveSystem.pointWeight z := by
  have hV:D.vertex z∈D.selectedVertices U:=Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have hF:=hp _ (D.selectedVertices_subset U hV)
  unfold boolReal ReserveSystem.flipSelected
  rw [if_pos hV,hF]
  exact D.preset_flip_change z

def ReserveSystem.operationMoment {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d)
    (T:Finset (Fin n)):ℝ :=
  switchSign (reservePolarity op)*switchMomentSum (D.embedding op) (D.base op) T

theorem ReserveSystem.operationMoment_low {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d)
    (T:Finset (Fin n)) (hT:T.card≤reserveDegree op) :
    D.operationMoment op T=if T=reserveMonomial op then switchSign (reservePolarity op) else 0 := by
  unfold ReserveSystem.operationMoment
  rw [actual_switch_moment _ _ _ hT,D.primary op]
  split_ifs <;> ring

theorem ReserveSystem.operationMoment_bound {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d)
    (T:Finset (Fin n)) : |D.operationMoment op T|≤(4:ℝ)^d := by
  unfold ReserveSystem.operationMoment
  rw [abs_mul]
  have h:|switchSign (reservePolarity op)|=1:=by cases reservePolarity op <;> norm_num [switchSign]
  rw [h,one_mul]
  exact (actual_switch_moment_bound _ _ _).trans (pow_le_pow_right₀ (by norm_num) (reserveDegree_le op))

theorem ReserveSystem.flipSelected_moment {n d:ℕ} (D:ReserveSystem n d) (f:BoolFunction n)
    (hp:∀x∈D.points,f x=D.preset x) (U:Finset (ReserveOperation n d)) (T:Finset (Fin n)) :
    moment (boolReal (D.flipSelected f U)) T=moment (boolReal f) T+∑ op∈U,D.operationMoment op T := by
  let Z:=selectedReservePoints U
  let V:=D.selectedVertices U
  let u:=fun x=>(boolReal (D.flipSelected f U) x-boolReal f x)*monomial T x
  have hDiff:moment (boolReal (D.flipSelected f U)) T-moment (boolReal f) T=∑ x:Cube n,u x := by
    unfold moment u
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro x _;ring
  have hSum:(∑ x:Cube n,u x)=∑ x∈V,u x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ V)
    intro x _ hx
    unfold u boolReal ReserveSystem.flipSelected
    rw [if_neg hx,sub_self,zero_mul]
  rw [hSum] at hDiff
  have hV:V=Z.image D.vertex:=rfl
  rw [hV,Finset.sum_image (fun _ _ _ _ h=>D.vertex_injective h)] at hDiff
  have hZ:(∑ z∈Z,u (D.vertex z))=∑ z∈Z,ReserveSystem.pointWeight z*monomial T (D.vertex z) := by
    apply Finset.sum_congr rfl
    intro z hz
    unfold u
    rw [D.flipSelected_at f hp U hz]
  rw [hZ] at hDiff
  have hSum':(∑ z∈Z,ReserveSystem.pointWeight z*monomial T (D.vertex z))=∑ op∈U,D.operationMoment op T := by
    unfold Z selectedReservePoints
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro op _
    rw [←Finset.univ_product_univ,Finset.sum_product]
    unfold ReserveSystem.operationMoment switchMomentSum
    simp only [ReserveSystem.pointWeight,ReserveSystem.vertex]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hSum'] at hDiff
  linarith

theorem reserve_bool_monotone_replace {n:ℕ} {P:Finset (Cube n)} (hP:isAntichain P) {f g:BoolFunction n}
    (hMono:Monotone f) (hOutside:∀x∉P,g x=f x)
    (hLower:∀x,∀y∈P,x<y→f x=false)
    (hUpper:∀x,∀y∈P,y<x→f x=true) : Monotone g := by
  intro x y hxy
  by_cases he:x=y
  · subst y;exact le_rfl
  have hlt:=lt_of_le_of_ne hxy he
  by_cases hx:x∈P
  · have hy:y∉P:=fun hy=>(hP x hx y hy he).1 hxy
    rw [hOutside y hy,hUpper y x hx hlt]
    cases g x <;> first | exact le_rfl | exact (by decide : (false:Bool)≤true)
  · by_cases hy:y∈P
    · rw [hOutside x hx,hLower x y hy hlt]
      cases g y <;> first | exact le_rfl | exact (by decide : (false:Bool)≤true)
    · rw [hOutside x hx,hOutside y hy]
      exact hMono hxy

end R572
