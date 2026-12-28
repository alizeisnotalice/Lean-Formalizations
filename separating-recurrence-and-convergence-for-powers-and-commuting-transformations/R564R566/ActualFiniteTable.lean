module
public import R564R566.PhysicalOrderedWord
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def physicalNeg {d:ℕ} (e:PhysicalRow d) : PhysicalRow d := (e.1,e.2.1,-e.2.2)

theorem physicalNeg_neg {d:ℕ} (e:PhysicalRow d) : physicalNeg (physicalNeg e)=e := by
  rcases e with ⟨x,j,m⟩; simp [physicalNeg]

theorem physicalNeg_step {d:ℕ} (e:PhysicalRow d) : physicalStep (physicalNeg e)= -physicalStep e := by
  simp [physicalNeg,physicalStep]

theorem physicalZero_step (d:ℕ) : physicalStep (physicalZero d)=0 := by simp [physicalZero,physicalStep]

theorem physicalStep_direction {d:ℕ} (e:PhysicalRow d) :
    (∃ i:Fin d,∃ t:ℤ,physicalStep e=t • axis i) ∨ (∃ t:ℤ,physicalStep e=t • diagonal d) := by
  rcases e with ⟨x,j,m⟩
  refine Fin.cases ?_ (fun i=>?_) j
  · exact Or.inr ⟨m,rfl⟩
  · exact Or.inl ⟨i,m,rfl⟩

theorem actual_finite_ordered_table {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:2≤k)
    (hL:(vandermondeL k:ZMod p)≠0)
    (hFactor:∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) :
    ∃ S:Finset (PhysicalRow (2*p-2)),physicalZero _ ∈ S ∧
      (∀ e∈S,physicalNeg e∈S) ∧
      (∀ l≤k,TableAdmitsDecay (fun i:Fin (l+1)=>(i.val:ℤ))
        (fun e:S=>e.val.1) (fun e:S=>physicalStep e.val) (labelQ p)) := by
  classical
  let d := 2*p-2
  obtain ⟨N,e,sg,hw,hl⟩ := physical_signed_word hp k hk hL hFactor
  let W : Finset (PhysicalRow d) := univ.image e
  let S : Finset (PhysicalRow d) := insert (physicalZero d) (W∪W.image physicalNeg)
  refine ⟨S,mem_insert_self _ _,?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · simp [S,physicalNeg,physicalZero]
    · rcases mem_union.mp hr with hr|hr
      · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hr))
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hr
        rw [physicalNeg_neg]
        exact mem_insert_of_mem (mem_union_left _ he)
  · intro l hlk
    let r : Fin N→S := fun j=>⟨e j,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))⟩
    intro w hFull
    apply actual_table_tensor_decay w _ _ (N:=N) (e:=r) (sign:=sg)
    refine ⟨fun j=>hFull _,hl,?_⟩
    intro i
    let a : Fin (l+1)→ℤ := fun i=>i.val
    let b : S→Lattice d := fun e=>e.val.1
    let st : S→Lattice d := fun e=>physicalStep e.val
    let row := finiteTableRow a b st
    change FreeGroup.mk (List.ofFn fun j=>(row (r j) i,sg j))=1
    apply FreeGroup.map_injective (f:=(Subtype.val : finiteColumnAlphabet a b st i → Lattice d)) Subtype.val_injective
    rw [map_one,freeGroup_map_list]
    have hh : ∀ j, (row (r j) i).val=physicalLetter i.val (e j) := by
      intro j
      change (e j).1 + (i.val:ℤ) • physicalStep (e j) = _
      rw [physicalLetter]; rfl
    simpa only [hh] using hw ⟨i.val,by omega⟩

theorem arbitrarily_large_actual_table (k B:ℕ) (hk:2≤k) :
    ∃ p:ℕ,∃ hp:p.Prime, letI : Fact p.Prime := ⟨hp⟩;
      2 < p ∧ B < p ∧ ∃ S:Finset (PhysicalRow (2*p-2)),physicalZero _ ∈ S ∧
      (∀ e∈S,physicalNeg e∈S) ∧
      (∀ l≤k,TableAdmitsDecay (fun i:Fin (l+1)=>(i.val:ℤ))
        (fun e:S=>e.val.1) (fun e:S=>physicalStep e.val) (labelQ p)) := by
  obtain ⟨p,hp,hp2,hB,hL,hFactor⟩ := choose_good_prime k B
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,hp2,hB,actual_finite_ordered_table hp2 k hk hL hFactor⟩

end PTZ.R564R566
