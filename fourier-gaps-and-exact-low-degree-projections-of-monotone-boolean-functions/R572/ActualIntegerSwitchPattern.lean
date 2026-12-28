module
public import R572.ActualFractionalRounding
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def switchSign (b:Bool) : ℝ := if b then 1 else -1
def switchPattern (dir b:Bool) (j:Fin 3) : Bool :=
  if j=0 then dir && b else if j=1 then b else !b
def switchWeight {k:ℕ} (a b:Fin k→Bool) : ℝ :=
  (∏ i,switchSign (a i))*(∏ i,switchSign (b i))
def switchVertex {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (a b:Fin k→Bool) (x:Fin n) : Bool :=
  if h:∃ij,e ij=x then switchPattern (a (Classical.choose h).1) (b (Classical.choose h).1) (Classical.choose h).2 else base a x

theorem switchVertex_triple {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (a b:Fin k→Bool) (i:Fin k) (j:Fin 3) :
    switchVertex e base a b (e (i,j))=switchPattern (a i) (b i) j := by
  unfold switchVertex
  let h:∃ij,e ij=e (i,j):=⟨(i,j),rfl⟩
  rw [dif_pos h]
  have he:Classical.choose h=(i,j):=e.injective (Classical.choose_spec h)
  rw [he]

theorem switchVertex_outside {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (a b:Fin k→Bool) {x:Fin n} (hx:¬∃ij,e ij=x) : switchVertex e base a b x=base a x := by
  unfold switchVertex;rw [dif_neg hx]

theorem switchPattern_one (a b:Bool) : switchPattern a b 1=b := by simp [switchPattern]
theorem switchPattern_two (a b:Bool) : switchPattern a b 2= !b := by simp [switchPattern]

theorem switch_same_direction_incomparable {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (a:Fin k→Bool) {b c:Fin k→Bool} (hbc:b≠c) :
    ¬switchVertex e base a b ≤ switchVertex e base a c ∧ ¬switchVertex e base a c ≤ switchVertex e base a b := by
  have he:∃i,b i≠c i:=by by_contra! h;exact hbc (funext h)
  obtain ⟨i,hi⟩:=he
  constructor <;> intro h
  · have h1:=h (e (i,1))
    have h2:=h (e (i,2))
    simp only [switchVertex_triple,switchPattern_one,switchPattern_two] at h1 h2
    cases hb:b i <;> cases hc:c i <;> simp_all <;> first | exact (by decide : ¬ ((true:Bool) ≤ false)) h1 | exact (by decide : ¬ ((true:Bool) ≤ false)) h2
  · have h1:=h (e (i,1))
    have h2:=h (e (i,2))
    simp only [switchVertex_triple,switchPattern_one,switchPattern_two] at h1 h2
    cases hb:b i <;> cases hc:c i <;> simp_all <;> first | exact (by decide : ¬ ((true:Bool) ≤ false)) h1 | exact (by decide : ¬ ((true:Bool) ≤ false)) h2

theorem switchWeight_abs {k:ℕ} (a b:Fin k→Bool):|switchWeight a b|=1 := by
  unfold switchWeight
  rw [abs_mul]
  simp_rw [Finset.abs_prod]
  have h (x:Bool):|switchSign x|=1:=by cases x <;> norm_num [switchSign]
  simp [h]

theorem switchWeight_values {k:ℕ} (a b:Fin k→Bool):switchWeight a b=1∨switchWeight a b= -1 := by
  exact abs_eq (by norm_num) |>.mp (switchWeight_abs a b)

def localPatternMoment (a b:Bool) (T:Finset (Fin 3)) : ℝ :=
  ∏ j∈T,boolVal (switchPattern a b j)

theorem localPatternMoment_empty (a b:Bool) : localPatternMoment a b ∅=1 := by simp [localPatternMoment]

theorem localPatternMoment_single (a b:Bool) (j:Fin 3) :
    localPatternMoment a b {j}=boolVal (switchPattern a b j) := by simp [localPatternMoment]

theorem localSwitch_empty (a:Bool) : (∑ b:Bool,switchSign b*localPatternMoment a b ∅)=0 := by
  rw [Fintype.sum_bool];norm_num [switchSign,localPatternMoment]

theorem localSwitch_single (j:Fin 3) :
    (∑ a:Bool,switchSign a*(∑ b:Bool,switchSign b*localPatternMoment a b {j}))=
      if j=0 then (1:ℝ) else 0 := by
  fin_cases j <;> simp [Fintype.sum_bool,switchSign,localPatternMoment, switchPattern,boolVal] <;> norm_num

end R572
