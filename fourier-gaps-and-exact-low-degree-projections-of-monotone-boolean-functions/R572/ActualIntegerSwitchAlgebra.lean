module
public import R572.ActualIntegerSwitchPattern
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def switchPrimary {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.image (fun i:Fin k=>e (i,0))
def switchMomentSum {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n) (T:Finset (Fin n)) : ℝ :=
  ∑ a:Fin k→Bool,∑ b:Fin k→Bool,switchWeight a b*monomial T (switchVertex e base a b)

theorem switch_sign_neg (b:Bool) : switchSign (!b)= -switchSign b := by cases b <;> norm_num [switchSign]

theorem switchWeight_flip {k:ℕ} (a b:Fin k→Bool) (i:Fin k) :
    switchWeight a (flipCoord i b)= -switchWeight a b := by
  unfold switchWeight
  have h (g:Cube k) :(∏ j,switchSign (g j))=
      switchSign (g i)*∏ j∈Finset.univ.erase i,switchSign (g j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [h (flipCoord i b),h b]
  have hre:(∏ j∈Finset.univ.erase i,switchSign (flipCoord i b j))=
      ∏ j∈Finset.univ.erase i,switchSign (b j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flipCoord,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hre,show flipCoord i b i= !(b i) by simp [flipCoord],switch_sign_neg]
  ring

theorem switch_missed_triple_monomial {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (a b:Fin k→Bool) (T:Finset (Fin n)) {i:Fin k} (hMiss:∀j:Fin 3,e (i,j)∉T) :
    monomial T (switchVertex e base a (flipCoord i b))=monomial T (switchVertex e base a b) := by
  unfold monomial
  apply Finset.prod_congr rfl
  intro x hx
  by_cases h:∃ij,e ij=x
  · obtain ⟨⟨j,l⟩,rfl⟩:=h
    rw [switchVertex_triple,switchVertex_triple]
    have hne:j≠i:=fun he=>hMiss l (he ▸ hx)
    simp [flipCoord,Function.update_of_ne hne]
  · rw [switchVertex_outside e base a _ h,switchVertex_outside e base a _ h]

theorem switch_missed_triple_sum {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (T:Finset (Fin n)) {i:Fin k} (hMiss:∀j:Fin 3,e (i,j)∉T) :
    switchMomentSum e base T=0 := by
  unfold switchMomentSum
  apply Finset.sum_eq_zero
  intro a _
  let f:=fun b:Cube k=>switchWeight a b*monomial T (switchVertex e base a b)
  have h:=Equiv.sum_comp (flipEquiv i) f
  change (∑ b:Cube k,f (flipCoord i b))=∑ b:Cube k,f b at h
  have he:(fun b:Cube k=>f (flipCoord i b))=fun b=> -f b := by
    funext b
    unfold f
    rw [switchWeight_flip,switch_missed_triple_monomial e base a b T hMiss,neg_mul]
  rw [he,Finset.sum_neg_distrib] at h
  change (∑ b:Cube k,f b)=0
  linarith

theorem switch_all_hit_select {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (T:Finset (Fin n))
    (hT:T.card≤k) (hHit:∀i:Fin k,∃j:Fin 3,e (i,j)∈T) :
    ∃ j:Fin k→Fin 3,T=Finset.univ.image (fun i:Fin k=>e (i,j i)) := by
  choose j hj using hHit
  let U:=Finset.univ.image (fun i:Fin k=>e (i,j i))
  have hSub:U⊆T:=by intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx;exact hj i
  have hInj:Function.Injective (fun i:Fin k=>e (i,j i)):=fun i l he=>congrArg Prod.fst (e.injective he)
  have hCard:U.card=k:=by unfold U;rw [Finset.card_image_of_injective _ hInj];simp
  exact ⟨j,(Finset.eq_of_subset_of_card_le hSub (by omega)).symm⟩

theorem switch_image_monomial {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (j:Fin k→Fin 3) (a b:Fin k→Bool) :
    monomial (Finset.univ.image (fun i:Fin k=>e (i,j i))) (switchVertex e base a b)=
      ∏ i:Fin k,boolVal (switchPattern (a i) (b i) (j i)) := by
  unfold monomial
  rw [Finset.prod_image]
  · simp only [switchVertex_triple]
  · intro i _ l _ he
    exact congrArg Prod.fst (e.injective he)

theorem switch_image_eq_primary {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (j:Fin k→Fin 3) :
    Finset.univ.image (fun i:Fin k=>e (i,j i))=switchPrimary e ↔ ∀i,j i=0 := by
  constructor
  · intro h i
    have hm:e (i,j i)∈Finset.univ.image (fun i:Fin k=>e (i,j i)):=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [h] at hm
    obtain ⟨l,_,hl⟩:=Finset.mem_image.mp hm
    exact (congrArg Prod.snd (e.injective hl)).symm
  · intro h
    unfold switchPrimary
    congr 1
    funext i
    rw [h i]

theorem switchMomentSum_image {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n) (j:Fin k→Fin 3) :
    switchMomentSum e base (Finset.univ.image (fun i:Fin k=>e (i,j i)))=
      if (∀i,j i=0) then 1 else 0 := by
  unfold switchMomentSum
  simp_rw [switch_image_monomial, switchWeight,←Finset.prod_mul_distrib]
  have he (a b:Fin k→Bool):
      (∏ i:Fin k,switchSign (a i)*switchSign (b i)*boolVal (switchPattern (a i) (b i) (j i)))=
        (∏ i:Fin k,switchSign (a i)*(switchSign (b i)*boolVal (switchPattern (a i) (b i) (j i)))) := by
    apply Finset.prod_congr rfl;intro i _;ring
  simp_rw [he]
  have hInner (a:Fin k→Bool):
      (∑ b:Fin k→Bool,∏ i:Fin k,switchSign (a i)*(switchSign (b i)*boolVal (switchPattern (a i) (b i) (j i))))=
      ∏ i:Fin k,∑ b:Bool,switchSign (a i)*(switchSign b*boolVal (switchPattern (a i) b (j i))) :=
    (Fintype.prod_sum (fun i:Fin k=>fun b:Bool=>switchSign (a i)*(switchSign b*boolVal (switchPattern (a i) b (j i))))).symm
  simp_rw [hInner]
  have h (i:Fin k) (a:Fin k→Bool):
      (∑ b:Bool,switchSign (a i)*(switchSign b*boolVal (switchPattern (a i) b (j i))))=
        switchSign (a i)*(∑ b:Bool,switchSign b*boolVal (switchPattern (a i) b (j i))) := by rw [Finset.mul_sum]
  simp_rw [h]
  rw [←Fintype.prod_sum (fun i:Fin k=>fun a:Bool=>switchSign a*(∑ b:Bool,switchSign b*boolVal (switchPattern a b (j i))))]
  simp_rw [←localPatternMoment_single,localSwitch_single]
  by_cases hAll:∀i,j i=0
  · simp [hAll]
  · push_neg at hAll
    obtain ⟨i,hi⟩:=hAll
    have hNo:¬∀i,j i=0:=fun h=>hi (h i)
    rw [if_neg hNo]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem actual_switch_moment {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (T:Finset (Fin n)) (hT:T.card≤k) :
    switchMomentSum e base T=if T=switchPrimary e then 1 else 0 := by
  by_cases hHit:∀i:Fin k,∃j:Fin 3,e (i,j)∈T
  · obtain ⟨j,hj⟩:=switch_all_hit_select e T hT hHit
    rw [hj,switchMomentSum_image]
    by_cases H:∀i,j i=0
    · rw [if_pos H,if_pos ((switch_image_eq_primary e j).mpr H)]
    · rw [if_neg H,if_neg (fun h=>H ((switch_image_eq_primary e j).mp h))]
  · push_neg at hHit
    obtain ⟨i,hi⟩:=hHit
    rw [switch_missed_triple_sum e base T hi,if_neg]
    intro h
    apply hi 0
    rw [h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem actual_switch_moment_bound {n k:ℕ} (e:Fin k×Fin 3 ↪ Fin n) (base:(Fin k→Bool)→Cube n)
    (T:Finset (Fin n)) : |switchMomentSum e base T|≤(4:ℝ)^k := by
  unfold switchMomentSum
  calc
    _ ≤ ∑ a:Fin k→Bool,|∑ b:Fin k→Bool,switchWeight a b*monomial T (switchVertex e base a b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a:Fin k→Bool,∑ b:Fin k→Bool,|switchWeight a b*monomial T (switchVertex e base a b)| :=
      Finset.sum_le_sum fun a _=>Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a:Fin k→Bool,∑ b:Fin k→Bool,(1:ℝ) := by
      apply Finset.sum_le_sum;intro a _
      apply Finset.sum_le_sum;intro b _
      have H:=monomial_range T (switchVertex e base a b)
      rw [abs_mul,switchWeight_abs,one_mul,abs_of_nonneg H.1]
      exact H.2
    _ = _ := by simp [Fintype.card_fun,Fintype.card_bool,←mul_pow] <;> norm_num

end R572
