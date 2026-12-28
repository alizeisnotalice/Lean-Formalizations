module
public import R572.ActualBalancedGapLower
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def disagreementCoords {n:ℕ} (f:BoolFunction n) (x:Cube n):Finset (Fin n):=
  Finset.univ.filter (fun i=>f x≠f (flipCoord i x))
def inferenceDirection {n:ℕ} (f:BoolFunction n) (x:Cube n):Finset (Fin n):=
  if f x then positiveSet x else (positiveSet x)ᶜ
def inferenceNeighbors {n:ℕ} (f:BoolFunction n) (x:Cube n):Finset (Cube n):=
  ((inferenceDirection f x)\disagreementCoords f x).image (fun i=>flipCoord i x)
def certifies {n:ℕ} (f:BoolFunction n) (x y:Cube n):Prop :=
  (x≤y∧f y=false)∨(y≤x∧f y=true)
def undecided {n:ℕ} (U:Finset (Cube n)) (f:BoolFunction n):Finset (Cube n):=
  Finset.univ.filter (fun x=>¬∃y∈U,certifies f x y)

theorem flipCoord_coord {n:ℕ} (i:Fin n) (x:Cube n) : flipCoord i x i= !(x i) := by simp [flipCoord]
theorem flipCoord_other {n:ℕ} (i j:Fin n) (h:j≠i) (x:Cube n) : flipCoord i x j=x j := by simp [flipCoord,Function.update_of_ne h]
theorem flipCoord_index_inj {n:ℕ} (x:Cube n):Function.Injective (fun i:Fin n=>flipCoord i x) := by
  intro i j h
  by_contra! hne
  have he:=congrFun h i
  change flipCoord i x i=flipCoord j x i at he
  rw [flipCoord_coord,flipCoord_other j i hne] at he
  cases x i <;> simp_all

theorem flipCoord_lowers {n:ℕ} {i:Fin n} {x:Cube n} (hx:x i=true) : flipCoord i x≤x := by
  intro j
  by_cases he:j=i
  · subst j;rw [flipCoord_coord,hx];exact Bool.false_le _
  · rw [flipCoord_other i j he]
theorem flipCoord_raises {n:ℕ} {i:Fin n} {x:Cube n} (hx:x i=false) : x≤flipCoord i x := by
  intro j
  by_cases he:j=i
  · subst j;rw [hx];exact Bool.false_le _
  · rw [flipCoord_other i j he]

theorem inferenceNeighbors_certify {n:ℕ} (f:BoolFunction n) (x:Cube n) {y:Cube n}
    (hy:y∈inferenceNeighbors f x) : certifies f x y := by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨hDir,hDis⟩:=Finset.mem_sdiff.mp hi
  have hSame:f x=f (flipCoord i x) := by
    by_contra! h
    exact hDis (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  cases hx:f x
  · have hI:i∉positiveSet x:=by simpa [inferenceDirection,hx] using hDir
    have hBit:x i=false:=by cases hb:x i <;> simp_all [positiveSet]
    exact Or.inl ⟨flipCoord_raises hBit,hSame.symm.trans hx⟩
  · have hI:i∈positiveSet x:=by simpa [inferenceDirection,hx] using hDir
    have hBit:x i=true:=(Finset.mem_filter.mp hI).2
    exact Or.inr ⟨flipCoord_lowers hBit,hSame.symm.trans hx⟩

theorem inferenceNeighbors_count {n:ℕ} (f:BoolFunction n) (x:Cube n)
    (hW1:(n:ℝ)/4≤weight x) (hW2:(weight x:ℝ)≤3*(n:ℝ)/4)
    (hD:((disagreementCoords f x).card:ℝ)≤(n:ℝ)/8) :
    (n:ℝ)/8≤(inferenceNeighbors f x).card := by
  have hDir:(n:ℝ)/4≤(inferenceDirection f x).card := by
    unfold inferenceDirection
    cases h:f x
    · simp only [h,Bool.false_eq_true,if_false,Finset.card_compl,Fintype.card_fin,positiveSet_card]
      rw [Nat.cast_sub (show weight x≤n from R274.hammingWeight_le x)]
      linarith
    · simpa [h,positiveSet_card] using hW1
  have hSub:inferenceDirection f x⊆(inferenceDirection f x\disagreementCoords f x)∪disagreementCoords f x := by intro i hi;by_cases h:i∈disagreementCoords f x <;> simp [hi,h]
  have hC:((inferenceDirection f x).card:ℝ)≤((inferenceDirection f x\disagreementCoords f x).card:ℝ)+(disagreementCoords f x).card := by
    exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  unfold inferenceNeighbors
  rw [Finset.card_image_of_injective _ (flipCoord_index_inj x)]
  linarith

theorem disagreement_mean {n:ℕ} (f:BoolFunction n) :
    cubeMean (fun x=>((disagreementCoords f x).card:ℝ))=totalInfluence f := by
  have he:(fun x=>((disagreementCoords f x).card:ℝ))=fun x=>∑ i:Fin n,if f x≠f (flipCoord i x) then (1:ℝ) else 0 := by
    funext x
    unfold disagreementCoords
    rw [Finset.sum_ite]
    simp
  rw [he,mean_sum]
  rfl

theorem undecided_no_inference {n:ℕ} (U:Finset (Cube n)) (f:BoolFunction n) {x:Cube n} (hx:x∈undecided U f) :
    ∀ y∈inferenceNeighbors f x,y∉U := by
  intro y hy hU
  exact (Finset.mem_filter.mp hx).2 ⟨y,hU,inferenceNeighbors_certify f x hy⟩

theorem certificate_same_value {n:ℕ} {f g:BoolFunction n} (hf:Monotone f) (hg:Monotone g)
    {x y:Cube n} (h:certifies f x y) (he:f y=g y) : f x=g x := by
  rcases h with ⟨hxy,hy⟩|⟨hyx,hy⟩
  · have h1:=hf hxy
    have h2:=hg hxy
    rw [hy] at h1
    rw [←he,hy] at h2
    cases hx:f x <;> cases hG:g x <;> simp_all
    all_goals first | exact False.elim ((by decide : ¬((true:Bool)≤false)) h1) | exact False.elim ((by decide : ¬((true:Bool)≤false)) h2)
  · have h1:=hf hyx
    have h2:=hg hyx
    rw [hy] at h1
    rw [←he,hy] at h2
    cases hx:f x <;> cases hG:g x <;> simp_all
    all_goals first | exact False.elim ((by decide : ¬((true:Bool)≤false)) h1) | exact False.elim ((by decide : ¬((true:Bool)≤false)) h2)

theorem undecided_record_eq {n:ℕ} (U:Finset (Cube n)) {f g:BoolFunction n} (h:∀y∈U,f y=g y) :
    undecided U f=undecided U g := by
  ext x
  simp only [undecided,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hn hg
    obtain ⟨y,hy,hC⟩:=hg
    exact hn ⟨y,hy,by simpa [certifies,←h y hy] using hC⟩
  · intro hn hf
    obtain ⟨y,hy,hC⟩:=hf
    exact hn ⟨y,hy,by simpa [certifies,h y hy] using hC⟩

end R572
