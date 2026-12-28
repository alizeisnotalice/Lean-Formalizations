module
public import R572.ActualReserveSystem
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def cubeBelow {n:ℕ} (x:Cube n):Finset (Cube n):=Finset.univ.filter (fun y=>y≤x)
def cubeAbove {n:ℕ} (x:Cube n):Finset (Cube n):=Finset.univ.filter (fun y=>x≤y)
def cubeComparable {n:ℕ} (x:Cube n):Finset (Cube n):=cubeBelow x∪cubeAbove x

def cubeFromFinset {n:ℕ} (S:Finset (Fin n)):Cube n:=fun i=>decide (i∈S)

theorem positiveSet_cubeFromFinset {n:ℕ} (S:Finset (Fin n)) : positiveSet (cubeFromFinset S)=S := by
  ext i
  simp [positiveSet,cubeFromFinset]

theorem positiveSet_subset_iff {n:ℕ} {x y:Cube n}:positiveSet x⊆positiveSet y↔x≤y := by
  constructor
  · intro h i
    cases hx:x i <;> cases hy:y i
    · exact le_rfl
    · exact (by decide : (false:Bool)≤true)
    · have hi:i∈positiveSet x:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      have he: y i=true:=(Finset.mem_filter.mp (h hi)).2
      rw [hy] at he
      contradiction
    · exact le_rfl
  · exact positiveSet_subset

theorem cubeBelow_card {n:ℕ} (x:Cube n):(cubeBelow x).card=2^(weight x) := by
  have he:(cubeBelow x).image positiveSet=(positiveSet x).powerset := by
    ext S
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_powerset.mpr (positiveSet_subset (Finset.mem_filter.mp hy).2)
    · intro h
      refine Finset.mem_image.mpr ⟨cubeFromFinset S,?_,positiveSet_cubeFromFinset S⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,positiveSet_subset_iff.mp ?_⟩
      rw [positiveSet_cubeFromFinset]
      exact Finset.mem_powerset.mp h
  have h:=congrArg Finset.card he
  rw [Finset.card_image_of_injective _ positiveSet_injective,Finset.card_powerset] at h
  exact h

theorem complementCube_order {n:ℕ} {x y:Cube n}:complementCube n x≤complementCube n y↔y≤x := by
  constructor
  · intro h i
    have hh:=h i
    change (!(x i))≤(!(y i)) at hh
    cases hx:x i <;> cases hy:y i <;> simp [hx,hy] at hh ⊢
    all_goals first | exact (by decide : (false:Bool)≤true) | exact le_rfl | exact False.elim ((by decide : ¬((true:Bool)≤false)) hh)
  · intro h i
    have hh:=h i
    change (!(x i))≤(!(y i))
    cases hx:x i <;> cases hy:y i <;> simp [hx,hy] at hh ⊢
    all_goals first | exact (by decide : (false:Bool)≤true) | exact le_rfl | exact False.elim ((by decide : ¬((true:Bool)≤false)) hh)

theorem complementCube_weight {n:ℕ} (x:Cube n):weight (complementCube n x)=n-weight x := by
  have he:positiveSet (complementCube n x)=(positiveSet x)ᶜ := by
    ext i
    cases h:x i <;> simp [positiveSet,complementCube,h]
  have h:=congrArg Finset.card he
  rwa [Finset.card_compl,Fintype.card_fin] at h

theorem cubeAbove_card {n:ℕ} (x:Cube n):(cubeAbove x).card=2^(n-weight x) := by
  have he:(cubeAbove x).map (complementCube n).toEmbedding=cubeBelow (complementCube n x) := by
    ext y
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,complementCube_order.mpr (Finset.mem_filter.mp hz).2⟩
    · intro h
      let z:=(complementCube n).symm y
      have hz:complementCube n z=y:=(complementCube n).apply_symm_apply y
      refine Finset.mem_map.mpr ⟨z,?_,hz⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,complementCube_order.mp ?_⟩
      rw [hz]
      exact (Finset.mem_filter.mp h).2
  have h:=congrArg Finset.card he
  rw [Finset.card_map,cubeBelow_card,complementCube_weight] at h
  exact h

theorem comparableRegion_biUnion {n:ℕ} (P:Finset (Cube n)) :
    comparableRegion P=P.biUnion cubeComparable := by
  ext x
  simp [comparableRegion,cubeComparable,cubeBelow,cubeAbove]

theorem comparableRegion_lower {n:ℕ} (P:Finset (Cube n)) (hP:P.Nonempty) :
    2^(n/2)≤(comparableRegion P).card := by
  obtain ⟨x,hx⟩:=hP
  have hB:cubeBelow x⊆comparableRegion P:=fun y hy=>
    (mem_comparableRegion P y).mpr ⟨x,hx,Or.inl (Finset.mem_filter.mp hy).2⟩
  have hA:cubeAbove x⊆comparableRegion P:=fun y hy=>
    (mem_comparableRegion P y).mpr ⟨x,hx,Or.inr (Finset.mem_filter.mp hy).2⟩
  by_cases hw:n/2≤weight x
  · have h:=Finset.card_le_card hB
    rw [cubeBelow_card] at h
    exact (Nat.pow_le_pow_right (by decide : 0<2) hw).trans h
  · have hW:n/2≤n-weight x:=by omega
    have h:=Finset.card_le_card hA
    rw [cubeAbove_card] at h
    exact (Nat.pow_le_pow_right (by decide : 0<2) hW).trans h

theorem reserve_comparable_upper {n d:ℕ} (D:ReserveSystem n d) :
    (comparableRegion D.points).card≤(D.points.card)*2^(n/2+3*d+2) := by
  rw [comparableRegion_biUnion]
  calc
    _ ≤ ∑ x∈D.points,(cubeComparable x).card := Finset.card_biUnion_le
    _ ≤ ∑ x∈D.points,2^(n/2+3*d+2) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨h1,h2⟩:=D.point_weight_interval hx
      have hN:n-weight x≤n/2+3*d+1 := by omega
      have hW:weight x≤n/2+3*d+1:=by omega
      have hB:=Nat.pow_le_pow_right (by decide : 0<2) hW
      have hA:=Nat.pow_le_pow_right (by decide : 0<2) hN
      have hh:=Finset.card_union_le (cubeBelow x) (cubeAbove x)
      rw [cubeBelow_card,cubeAbove_card] at hh
      unfold cubeComparable
      rw [show n/2+3*d+2=(n/2+3*d+1)+1 by omega,pow_succ]
      omega
    _=_ := by simp

end R572
