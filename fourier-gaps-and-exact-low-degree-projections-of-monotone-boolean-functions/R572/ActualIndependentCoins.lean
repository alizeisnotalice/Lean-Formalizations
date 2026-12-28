module
public import R572.ActualReserveOverwrite
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem product_single_expectation {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℝ) (hp:∀i,p i∈Icc (0:ℝ) 1) (x:ι) (F:Bool→ℝ) :
    finiteExpectation (productWeight (fun i=>bitWeight (p i))) (fun ω=>F (ω x))=
      finiteExpectation (bitWeight (p x)) F := by
  let f:ι→Bool→ℝ:=fun i b=>if i=x then F b else 1
  have he:(fun ω:ι→Bool=>F (ω x))=fun ω=>∏ i,f i (ω i) := by
    funext ω
    unfold f
    rw [Finset.prod_ite_eq'];simp
  rw [he,productExpectation_factor]
  have h (i:ι):finiteExpectation (bitWeight (p i)) (f i)=
      if i=x then finiteExpectation (bitWeight (p x)) F else 1 := by
    by_cases hi:i=x
    · subst i;simp [f]
    · rw [if_neg hi];unfold f
      simp only [if_neg hi]
      exact finiteExpectation_const (bitWeight_probability (hp i)) 1
  simp_rw [h]
  rw [Finset.prod_ite_eq'];simp

theorem product_pair_expectation {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℝ) (hp:∀i,p i∈Icc (0:ℝ) 1) {x y:ι} (hxy:x≠y) (F G:Bool→ℝ) :
    finiteExpectation (productWeight (fun i=>bitWeight (p i))) (fun ω=>F (ω x)*G (ω y))=
      finiteExpectation (bitWeight (p x)) F*finiteExpectation (bitWeight (p y)) G := by
  let f:ι→Bool→ℝ:=fun i b=>(if i=x then F b else 1)*(if i=y then G b else 1)
  have he:(fun ω:ι→Bool=>F (ω x)*G (ω y))=fun ω=>∏ i,f i (ω i) := by
    funext ω
    unfold f
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq'];simp
  rw [he,productExpectation_factor]
  have h (i:ι):finiteExpectation (bitWeight (p i)) (f i)=
      (if i=x then finiteExpectation (bitWeight (p x)) F else 1)*
      (if i=y then finiteExpectation (bitWeight (p y)) G else 1) := by
    by_cases hx:i=x
    · subst i;simp [f,hxy]
    · by_cases hy:i=y
      · subst i;simp [f,hxy.symm]
      · unfold f
        simp only [if_neg hx,if_neg hy,one_mul]
        exact finiteExpectation_const (bitWeight_probability (hp i)) 1
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq'];simp

theorem centered_coin_mean (p:ℝ) :
    finiteExpectation (bitWeight p) (fun b=>boolVal b-p)=0 := by
  unfold finiteExpectation
  rw [Fintype.sum_bool];norm_num [bitWeight,boolVal];ring

theorem centered_coin_sq (p:ℝ) (hp:p∈Icc (0:ℝ) 1) :
    finiteExpectation (bitWeight p) (fun b=>(boolVal b-p)^2)≤1 := by
  have he:finiteExpectation (bitWeight p) (fun b=>(boolVal b-p)^2)=p*(1-p) := by
    unfold finiteExpectation
    rw [Fintype.sum_bool];norm_num [bitWeight,boolVal];ring
  rw [he];nlinarith [sq_nonneg (p-1/2)]

def coinProbability {n:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ) (x:Cube n) : ℝ :=
  if x∈A then H x else 0
def coinWeight {n:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ) : (Cube n→Bool)→ℝ :=
  productWeight (fun x=>bitWeight (coinProbability A H x))
def coinIncrement {n:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ) (ω:Cube n→Bool) (x:Cube n) : ℝ :=
  if x∈A then boolVal (ω x)-H x else 0

theorem coinProbability_range {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} (hH:∀x∈A,H x∈Icc (0:ℝ) 1)
    (x:Cube n) : coinProbability A H x∈Icc (0:ℝ) 1 := by
  unfold coinProbability
  split_ifs with hx
  · exact hH x hx
  · exact ⟨le_rfl,by norm_num⟩

theorem coinWeight_probability {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} (hH:∀x∈A,H x∈Icc (0:ℝ) 1) :
    probabilityWeight (coinWeight A H) :=
  productWeight_probability _ fun x=>bitWeight_probability (coinProbability_range A hH x)

theorem coinIncrement_pair {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} (hH:∀x∈A,H x∈Icc (0:ℝ) 1)
    {x y:Cube n} (hxy:x≠y) : finiteExpectation (coinWeight A H) (fun ω=>coinIncrement A H ω x*coinIncrement A H ω y)=0 := by
  have hw:=coinWeight_probability A hH
  by_cases hx:x∈A
  · by_cases hy:y∈A
    · unfold coinIncrement
      simp only [if_pos hx,if_pos hy,coinWeight]
      rw [product_pair_expectation _ (coinProbability_range A hH) hxy (fun b=>boolVal b-H x) (fun b=>boolVal b-H y)]
      simp only [coinProbability,if_pos hx,if_pos hy,centered_coin_mean,mul_zero]
    · unfold coinIncrement
      simp only [if_neg hy,mul_zero]
      exact finiteExpectation_const hw 0
  · unfold coinIncrement
    simp only [if_neg hx,zero_mul]
    exact finiteExpectation_const hw 0

theorem coinIncrement_sq {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} (hH:∀x∈A,H x∈Icc (0:ℝ) 1)
    (x:Cube n) : finiteExpectation (coinWeight A H) (fun ω=>coinIncrement A H ω x^2)≤1 := by
  by_cases hx:x∈A
  · unfold coinIncrement coinWeight
    simp only [if_pos hx]
    rw [product_single_expectation _ (coinProbability_range A hH) x (fun b=>(boolVal b-H x)^2)]
    simp only [coinProbability,if_pos hx]
    exact centered_coin_sq _ (hH x hx)
  · unfold coinIncrement
    simp only [if_neg hx,zero_pow (by decide : (2:ℕ)≠0)]
    rw [finiteExpectation_const (coinWeight_probability A hH) 0]
    norm_num

end R572
