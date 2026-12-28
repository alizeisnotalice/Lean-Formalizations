module
public import R572.ActualIndependentCoins
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def lowIndex (n k:ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter (fun S=>S.card≤k)

theorem independent_coin_coeff_variance {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ}
    (hH:∀x∈A,H x∈Icc (0:ℝ) 1) (S:Finset (Fin n)) :
    finiteExpectation (coinWeight A H) (fun ω=>coeff (coinIncrement A H ω) S^2)≤1/(2:ℝ)^n := by
  let W:=coinWeight A H
  let V:=coinIncrement A H
  let v (x:Cube n) (ω:Cube n→Bool):ℝ:=V ω x*walsh S x
  have hExp (x y:Cube n):
      finiteExpectation W (fun ω=>v x ω*v y ω)=
       if x=y then finiteExpectation W (fun ω=>V ω x^2) else 0 := by
    have he:(fun ω=>v x ω*v y ω)=fun ω=>(walsh S x*walsh S y)*(V ω x*V ω y) := by
      funext ω;unfold v;ring
    rw [he,finiteExpectation_smul]
    by_cases hx:x=y
    · subst y
      rw [if_pos rfl,←pow_two,walsh_sq,one_mul]
      simp only [pow_two]
    · rw [if_neg hx,coinIncrement_pair A hH hx,mul_zero]
  have hEq : (fun ω=>coeff (V ω) S^2)=
      fun ω=>(1/((2:ℝ)^n)^2)*∑ x:Cube n,∑ y:Cube n,v x ω*v y ω := by
    funext ω
    unfold coeff cubeMean
    change ((∑ x:Cube n,v x ω)/(2:ℝ)^n)^2=_
    have hSq:(∑ x:Cube n,v x ω)^2=(∑ x:Cube n,∑ y:Cube n,v x ω*v y ω) := by
      rw [pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [div_pow,hSq];ring
  change finiteExpectation W (fun ω=>coeff (V ω) S^2)≤_
  rw [hEq,finiteExpectation_smul,finiteExpectation_finset_sum]
  simp_rw [finiteExpectation_finset_sum,hExp]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hS: (∑ x:Cube n,finiteExpectation W (fun ω=>V ω x^2))≤(2:ℝ)^n := by
    calc
      _ ≤ ∑ x:Cube n,(1:ℝ) := Finset.sum_le_sum fun x _=>coinIncrement_sq A hH x
      _=_ := by simp [Fintype.card_fun,Fintype.card_bool]
  calc
    _ ≤ (1/((2:ℝ)^n)^2)*(2:ℝ)^n := mul_le_mul_of_nonneg_left hS (by positivity)
    _=_ := by field_simp

theorem independent_coin_projection_variance {n k:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ}
    (hH:∀x∈A,H x∈Icc (0:ℝ) 1) :
    finiteExpectation (coinWeight A H) (fun ω=>cubeL2 (project k (coinIncrement A H ω))^2)
      ≤ (lowIndex n k).card/(2:ℝ)^n := by
  simp_rw [cubeL2_sq,parseval,coeff_project]
  rw [finiteExpectation_finset_sum]
  have he (S:Finset (Fin n)) :
      finiteExpectation (coinWeight A H) (fun ω=>(if S.card≤k then coeff (coinIncrement A H ω) S else 0)^2)≤
        if S.card≤k then (1:ℝ)/(2:ℝ)^n else 0 := by
    by_cases h:S.card≤k
    · simp only [if_pos h];exact independent_coin_coeff_variance A hH S
    · simp only [if_neg h,zero_pow (by decide : (2:ℕ)≠0)]
      rw [finiteExpectation_const (coinWeight_probability A hH)]
  calc
    _ ≤ _ := Finset.sum_le_sum fun S _=>he S
    _ = _ := by
      rw [←Finset.sum_filter]
      change (∑ S∈lowIndex n k,(1:ℝ)/(2:ℝ)^n)=_
      simp [div_eq_mul_inv,mul_comm]

theorem choose_coin_small_projection {n k:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ}
    (hH:∀x∈A,H x∈Icc (0:ℝ) 1) :
    ∃ ω,cubeL2 (project k (coinIncrement A H ω))≤Real.sqrt ((lowIndex n k).card/(2:ℝ)^n) := by
  obtain ⟨ω,hω⟩:=finiteExpectation_exists_le (coinWeight_probability A hH)
      (fun ω=>cubeL2 (project k (coinIncrement A H ω))^2)
  refine ⟨ω,?_⟩
  have h:=Real.sqrt_le_sqrt (hω.trans (independent_coin_projection_variance (k:=k) A hH))
  rwa [Real.sqrt_sq (cubeL2_nonneg _)] at h

end R572
