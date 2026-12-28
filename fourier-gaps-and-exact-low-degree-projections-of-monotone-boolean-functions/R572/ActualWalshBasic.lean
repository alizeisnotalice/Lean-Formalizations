module
public import R572.Definitions
public import R274.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def complementCube (n:ℕ) : Cube n ≃ Cube n :=
  {toFun:=fun x i=> !(x i),invFun:=fun x i=> !(x i),
    left_inv:=by intro x; funext i; simp,
    right_inv:=by intro x; funext i; simp}

theorem sigma_sq {n:ℕ} (i:Fin n) (x:Cube n) : sigma i x^2=1 := by
  cases h:x i <;> norm_num [sigma,boolVal,h]
theorem sigma_abs {n:ℕ} (i:Fin n) (x:Cube n) : |sigma i x|=1 := by
  cases h:x i <;> norm_num [sigma,boolVal,h]
theorem walsh_eq_R274 {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    walsh S x=R274.walshChar S (complementCube n x) := by
  unfold walsh R274.walshChar
  apply Finset.prod_congr rfl
  intro i hi
  cases h:x i <;> norm_num [sigma,boolVal,complementCube,h]
theorem walsh_abs {n:ℕ} (S:Finset (Fin n)) (x:Cube n) : |walsh S x|=1 := by
  rw [walsh_eq_R274]
  exact R274.walshChar_abs _ _
theorem walsh_sq {n:ℕ} (S:Finset (Fin n)) (x:Cube n) : walsh S x^2=1 := by
  rw [walsh_eq_R274]
  exact R274.walshChar_sq _ _
theorem walsh_empty {n:ℕ} (x:Cube n) : walsh ∅ x=1 := by simp [walsh]
theorem walsh_singleton {n:ℕ} (i:Fin n) (x:Cube n) : walsh {i} x=sigma i x := by simp [walsh]
theorem walsh_mul {n:ℕ} (S T:Finset (Fin n)) (x:Cube n) :
    walsh S x*walsh T x=walsh (symmDiff S T) x := by
  simp only [walsh_eq_R274,R274.walshChar_mul]

theorem mean_const {n:ℕ} (a:ℝ) : cubeMean (fun _:Cube n=>a)=a := by
  unfold cubeMean
  simp [Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
theorem mean_zero (n:ℕ) : cubeMean (fun _:Cube n=>0)=0 := mean_const 0
theorem mean_add {n:ℕ} (f g:Cube n→ℝ) : cubeMean (fun x=>f x+g x)=cubeMean f+cubeMean g := by
  unfold cubeMean
  rw [Finset.sum_add_distrib]
  ring
theorem mean_sub {n:ℕ} (f g:Cube n→ℝ) : cubeMean (fun x=>f x-g x)=cubeMean f-cubeMean g := by
  unfold cubeMean
  rw [Finset.sum_sub_distrib]
  ring
theorem mean_smul {n:ℕ} (a:ℝ) (f:Cube n→ℝ) :
    cubeMean (fun x=>a*f x)=a*cubeMean f := by
  unfold cubeMean
  rw [←Finset.mul_sum]
  ring
theorem mean_sum {n:ℕ} {ι:Type*} (S:Finset ι) (f:ι→Cube n→ℝ) :
    cubeMean (fun x=>∑ i∈S,f i x)=∑ i∈S,cubeMean (f i) := by
  unfold cubeMean
  rw [Finset.sum_comm,Finset.sum_div]
theorem mean_mono {n:ℕ} {f g:Cube n→ℝ} (h:∀ x,f x≤g x) : cubeMean f≤cubeMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _=>h x)) (by positivity)
theorem mean_nonnegative {n:ℕ} {f:Cube n→ℝ} (h:∀ x,0≤f x) : 0≤cubeMean f :=
  div_nonneg (Finset.sum_nonneg (fun x _=>h x)) (by positivity)
theorem mean_sq_nonnegative {n:ℕ} (f:Cube n→ℝ) : 0≤cubeMean (fun x=>f x^2) :=
  mean_nonnegative (fun x=>sq_nonneg _)
theorem mean_sq_eq_zero {n:ℕ} (f:Cube n→ℝ) :
    cubeMean (fun x=>f x^2)=0 ↔ ∀ x,f x=0 := by
  constructor
  · intro h x
    have H:∑ x:Cube n,f x^2=0 := (div_eq_zero_iff.mp h).resolve_right (by positivity)
    have Hx := Finset.single_le_sum (f:=fun x:Cube n=>f x^2) (fun y _=>sq_nonneg _) (Finset.mem_univ x)
    rw [H] at Hx
    nlinarith
  · intro h; simp [cubeMean,h]

theorem walsh_ortho {n:ℕ} (S T:Finset (Fin n)) :
    cubeMean (fun x=>walsh S x*walsh T x)=if S=T then 1 else 0 := by
  unfold cubeMean
  simp_rw [walsh_eq_R274]
  rw [Equiv.sum_comp (complementCube n) (fun x=>R274.walshChar S x*R274.walshChar T x),
    R274.sum_walshChar_mul]
  split_ifs <;> simp

theorem walsh_mean {n:ℕ} (S:Finset (Fin n)) :
    cubeMean (walsh S)=if S=∅ then 1 else 0 := by
  have H:=walsh_ortho S ∅
  simpa [walsh_empty] using H

theorem coeff_linearity_add {n:ℕ} (f g:Cube n→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>f x+g x) S=coeff f S+coeff g S := by
  unfold coeff
  simp_rw [add_mul]
  exact mean_add _ _
theorem coeff_linearity_smul {n:ℕ} (a:ℝ) (f:Cube n→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>a*f x) S=a*coeff f S := by
  unfold coeff
  simp_rw [mul_assoc]
  exact mean_smul _ _
theorem coeff_linearity_sum {n:ℕ} {ι:Type*} (I:Finset ι) (f:ι→Cube n→ℝ)
    (S:Finset (Fin n)) : coeff (fun x=>∑ i∈I,f i x) S=∑ i∈I,coeff (f i) S := by
  unfold coeff
  simp_rw [Finset.sum_mul]
  exact mean_sum _ _
theorem coeff_walsh {n:ℕ} (S T:Finset (Fin n)) : coeff (walsh S) T=if S=T then 1 else 0 :=
  walsh_ortho S T
theorem coeff_synthesis {n:ℕ} (c:Finset (Fin n)→ℝ) (T:Finset (Fin n)) :
    coeff (fun x=>∑ S:Finset (Fin n),c S*walsh S x) T=c T := by
  rw [coeff_linearity_sum]
  simp_rw [coeff_linearity_smul,coeff_walsh,mul_ite,mul_one,mul_zero]
  simp
end R572
