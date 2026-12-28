module
public import R572.ActualSymmetricBand
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem flipCoord_involution {n:ℕ} (i:Fin n) : Function.Involutive (flipCoord i) := by
  intro x
  funext j
  by_cases h:j=i <;> simp [flipCoord,Function.update,h]
def flipEquiv {n:ℕ} (i:Fin n) : Cube n≃Cube n := (flipCoord_involution i).toPerm

theorem walsh_flip {n:ℕ} (i:Fin n) (S:Finset (Fin n)) (x:Cube n) :
    walsh S (flipCoord i x)=(if i∈S then -1 else 1)*walsh S x := by
  by_cases hi:i∈S
  · have h1 : sigma i (flipCoord i x)= -sigma i x := by
      cases hx:x i <;> norm_num [sigma,boolVal,flipCoord,hx]
    have h2 : ∀ j∈S.erase i,sigma j (flipCoord i x)=sigma j x := by
      intro j hj; simp [sigma,flipCoord,(Finset.mem_erase.mp hj).1]
    have h3 : walsh S (flipCoord i x)=sigma i (flipCoord i x)*walsh (S.erase i) (flipCoord i x) := by
      unfold walsh
      exact (Finset.mul_prod_erase _ _ hi).symm
    have h4 : walsh S x=sigma i x*walsh (S.erase i) x := by
      unfold walsh; exact (Finset.mul_prod_erase _ _ hi).symm
    have h5 : walsh (S.erase i) (flipCoord i x)=walsh (S.erase i) x := Finset.prod_congr rfl h2
    rw [h3,h4,h5,h1,if_pos hi];ring
  · simp only [if_neg hi,one_mul]
    unfold walsh
    apply Finset.prod_congr rfl
    intro j hj
    have hji:j≠i := by rintro rfl;exact hi hj
    simp [sigma,flipCoord,hji]

theorem coeff_flip {n:ℕ} (f:Cube n→ℝ) (i:Fin n) (S:Finset (Fin n)) :
    coeff (fun x=>f (flipCoord i x)) S=(if i∈S then -1 else 1)*coeff f S := by
  have he:=Equiv.sum_comp (flipEquiv i) (fun x=>f (flipCoord i x)*walsh S x)
  have he' : ∑ x:Cube n, f x*walsh S (flipCoord i x)=∑ x:Cube n,f (flipCoord i x)*walsh S x := by
    change (∑ x:Cube n,f (flipCoord i (flipCoord i x))*walsh S (flipCoord i x))=_ at he
    have hF : ∀ x,flipCoord i (flipCoord i x)=x := flipCoord_involution i
    simpa only [hF] using he
  unfold coeff cubeMean
  rw [←he']
  simp_rw [walsh_flip]
  conv_lhs=>arg 1;arg 2;ext x;rw [mul_left_comm]
  rw [←Finset.mul_sum,mul_div_assoc]

def oddAlong {n:ℕ} (g:Cube n→ℝ) (i:Fin n) (x:Cube n) : ℝ :=
  (g x-g (flipCoord i x))/2

theorem oddAlong_coeff {n:ℕ} (g:Cube n→ℝ) (i:Fin n) (S:Finset (Fin n)) :
    coeff (oddAlong g i) S=if i∈S then coeff g S else 0 := by
  have H : oddAlong g i=fun x=>(1/2:ℝ)*(g x-g (flipCoord i x)) := by funext x;unfold oddAlong;ring
  have hc : coeff (fun x=>g x-g (flipCoord i x)) S = coeff g S - coeff (fun x=>g (flipCoord i x)) S := by
    unfold coeff; simp_rw [sub_mul]; exact mean_sub _ _
  rw [H,coeff_linearity_smul,hc,coeff_flip]
  split_ifs <;> ring

theorem influence_spectral {n:ℕ} (f:BoolFunction n) (i:Fin n) :
    influence f i=∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>i∈S),coeff (signReal f) S^2 := by
  have hp : (fun x=>oddAlong (signReal f) i x^2)=fun x=>if f x≠f (flipCoord i x) then (1:ℝ) else 0 := by
    funext x
    cases h:f x <;> cases h':f (flipCoord i x) <;> norm_num [oddAlong,signReal,boolReal,boolVal,h,h']
  rw [influence,←hp,parseval]
  simp_rw [oddAlong_coeff]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS;split_ifs <;> simp

theorem pointwise_influence_sign {n:ℕ} {f:BoolFunction n} (hf:Monotone f) (i:Fin n) (x:Cube n) :
    oddAlong (signReal f) i x*sigma i x=(if f x≠f (flipCoord i x) then 1 else 0) := by
  by_cases hx:x i=true
  · have hle : flipCoord i x  ≤  x := by
      intro j; by_cases h:j=i <;> simp [flipCoord,h,hx]
    have hm:=hf hle
    cases h:f x <;> cases h':f (flipCoord i x) <;> simp_all [oddAlong,signReal,boolReal,boolVal,sigma] <;> norm_num <;> exact (by decide : ¬ (true ≤ false)) hm
  · have hx':x i=false := by cases h:x i <;> simp_all
    have hle : x ≤ flipCoord i x := by
      intro j; by_cases h:j=i <;> simp [flipCoord,h,hx']
    have hm:=hf hle
    cases h:f x <;> cases h':f (flipCoord i x) <;> simp_all [oddAlong,signReal,boolReal,boolVal,sigma] <;> norm_num <;> exact (by decide : ¬ (true ≤ false)) hm

theorem influence_coeff {n:ℕ} {f:BoolFunction n} (hf:Monotone f) (i:Fin n) :
    influence f i=coeff (signReal f) {i} := by
  unfold influence
  simp_rw [←pointwise_influence_sign hf i]
  simp_rw [←walsh_singleton]
  change coeff (oddAlong (signReal f) i) {i}=_
  rw [oddAlong_coeff,if_pos (Finset.mem_singleton_self i)]

theorem influence_nonnegative {n:ℕ} (f:BoolFunction n) (i:Fin n) : 0 ≤ influence f i :=
  mean_nonnegative fun x=>by split_ifs <;> norm_num
theorem influence_le_one {n:ℕ} (f:BoolFunction n) (i:Fin n) : influence f i ≤ 1 := by
  rw [←mean_const (n:=n) (1:ℝ)]
  exact mean_mono fun x=>by split_ifs <;> norm_num

theorem influence_pos_iff {n:ℕ} (f:BoolFunction n) (i:Fin n) :
    0 < influence f i ↔ ∃ x,f x≠f (flipCoord i x) := by
  constructor
  · intro h
    by_contra! he
    unfold influence at h
    have hz : (fun x : Cube n=>if f x≠f (flipCoord i x) then (1:ℝ) else 0) = fun _=>0 := by
      funext y; rw [if_neg (not_not.mpr (he y))]
    rw [hz,mean_zero] at h
    exact (lt_irrefl 0) h
  · rintro ⟨x,hx⟩
    unfold influence cubeMean
    apply div_pos _ (by positivity)
    have h:=Finset.single_le_sum (s:=Finset.univ) (f:=fun y:Cube n=>if f y≠f (flipCoord i y) then (1:ℝ) else 0)
      (fun y _=>by split_ifs <;> positivity) (Finset.mem_univ x)
    have h' : (1:ℝ) ≤ ∑ y:Cube n,if f y≠f (flipCoord i y) then 1 else 0 := by simpa only [if_pos hx] using h
    exact lt_of_lt_of_le zero_lt_one h'

theorem totalInfluence_spectral {n:ℕ} (f:BoolFunction n) :
    totalInfluence f=∑ S:Finset (Fin n),(S.card:ℝ)*coeff (signReal f) S^2 := by
  unfold totalInfluence
  simp_rw [influence_spectral,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←Finset.sum_filter]
  have he : Finset.univ.filter (fun i:Fin n=>i∈S)=S := by ext i;simp
  rw [he,Finset.sum_const,nsmul_eq_mul]

theorem signReal_sq {n:ℕ} (f:BoolFunction n) (x:Cube n) : signReal f x^2=1 := by
  cases h:f x <;> norm_num [signReal,boolReal,boolVal,h]
theorem signReal_abs {n:ℕ} (f:BoolFunction n) (x:Cube n) : |signReal f x|=1 := by
  cases h:f x <;> norm_num [signReal,boolReal,boolVal,h]

theorem signReal_energy {n:ℕ} (f:BoolFunction n) :
    ∑ S:Finset (Fin n),coeff (signReal f) S^2=1 := by
  rw [←parseval];simp_rw [signReal_sq];exact mean_const 1
end R572
