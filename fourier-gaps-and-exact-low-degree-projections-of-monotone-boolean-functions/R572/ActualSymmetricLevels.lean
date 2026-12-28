module
public import R572.ActualSquareTail
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def symLevel {n:ℕ} (k:ℕ) : Cube n→ℝ :=
  fun x=> (Real.sqrt ((n.choose k:ℝ)))⁻¹*layerSynthesis k (fun _=>1) x

theorem layer_containing_card {n k:ℕ} (i:Fin n) (hk:0 < k) :
    ((layer n k).filter (fun S=>i∈S)).card=(n-1).choose (k-1) := by
  let D := Finset.powersetCard (k-1) (Finset.univ.erase i)
  have hD : D.card=(n-1).choose (k-1) := by
    simp [D,Finset.card_powersetCard,Finset.card_erase_of_mem]
  rw [←hD]
  refine Finset.card_bij' (fun S _=>S.erase i) (fun T _=>insert i T) ?_ ?_ ?_ ?_
  · intro S hS
    have hS' : S.card=k ∧ i∈S := by simpa [layer] using hS
    simp only [D,Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase i (Finset.subset_univ S), by simp [Finset.card_erase_of_mem hS'.2,hS'.1]⟩
  · intro T hT
    have ht:=Finset.mem_powersetCard.mp (show T∈D from hT)
    have hni : i∉T := fun hi=>by simpa using ht.1 hi
    simp [layer,Finset.card_insert_of_notMem hni,ht.2,show k-1+1=k by omega]
  · intro S hS
    exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro T hT
    have ht:=Finset.mem_powersetCard.mp (show T∈D from hT)
    have hni : i∉T := fun hi=>by simpa using ht.1 hi
    exact Finset.erase_insert hni

theorem symLevel_coeff {n k:ℕ} (S:Finset (Fin n)) :
    coeff (symLevel k) S = if S.card=k then (Real.sqrt ((n.choose k:ℝ)))⁻¹ else 0 := by
  unfold symLevel
  rw [coeff_linearity_smul,layerSynthesis_coeff]
  split_ifs <;> simp

theorem symLevel_degree {n k:ℕ} : degreeLE k (symLevel (n:=n) k) :=
  degree_smul _ (layerSynthesis_degree _)
theorem symLevel_inner {n j k:ℕ} (hj:j ≤ n) (hk:k ≤ n) :
    cubeMean (fun x:Cube n=>symLevel j x*symLevel k x)=if j=k then 1 else 0 := by
  rw [mean_mul_parseval]
  simp_rw [symLevel_coeff]
  by_cases h:j=k
  · subst k
    have hs : 0 < (Real.sqrt (n.choose j:ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hj)
    rw [if_pos rfl]
    have he : (∑ S:Finset (Fin n), (if S.card=j then (Real.sqrt (n.choose j:ℝ))⁻¹ else 0)*
        (if S.card=j then (Real.sqrt (n.choose j:ℝ))⁻¹ else 0)) =
         ∑ S∈layer n j,(Real.sqrt (n.choose j:ℝ))⁻¹*(Real.sqrt (n.choose j:ℝ))⁻¹ := by
      rw [layer,Finset.sum_filter]
      apply Finset.sum_congr rfl; intro S hS; split_ifs <;> simp
    rw [he]
    simp only [Finset.sum_const, nsmul_eq_mul,layer_card]
    have hsq:=Real.sq_sqrt (show 0 ≤ (n.choose j:ℝ) by positivity)
    field_simp
    nlinarith
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro S hS
    by_cases H:S.card=j <;> simp [H,h]

theorem symLevel_shift_nonneg {n j k:ℕ} (a:Fin n→ℝ) (ha:∀ i,0 ≤ a i) :
    0 ≤ cubeMean (fun x:Cube n=>symLevel j x*symLevel k x*linearWalsh a x) := by
  have he : (fun x:Cube n=>symLevel j x*symLevel k x*linearWalsh a x)=
      fun x=>((Real.sqrt (n.choose j:ℝ))⁻¹*(Real.sqrt (n.choose k:ℝ))⁻¹)*
        (layerSynthesis j (fun _=>1) x*layerSynthesis k (fun _=>1) x*linearWalsh a x) := by
    funext x; unfold symLevel; ring
  rw [he,mean_smul,layer_shift_inner]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro T hT
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> simp [ha]

theorem symLevel_raw_adjacent {n k:ℕ} (a:Fin n→ℝ) (hk:0 < k) :
    cubeMean (fun x:Cube n=>layerSynthesis (k-1) (fun _=>1) x*layerSynthesis k (fun _=>1) x*linearWalsh a x)=
      (((n-1).choose (k-1):ℕ):ℝ)*(∑ i:Fin n,a i) := by
  rw [layer_shift_adjacent _ _ _ hk]
  simp only [mul_one]
  have he (S:Finset (Fin n)) : ∑ i∈S,a i = ∑ i:Fin n,if i∈S then a i else 0 := by
    rw [←Finset.sum_filter]; congr 1;ext i;simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,layer_containing_card i hk]; simp

theorem choose_adjacent_sqrt {n k:ℕ} (hk:0 < k) (hkn:k ≤ n) :
    (((n-1).choose (k-1):ℕ):ℝ) /
      (Real.sqrt (n.choose (k-1):ℝ)*Real.sqrt (n.choose k:ℝ)) =
      Real.sqrt ((k:ℝ)*((n-k+1:ℕ):ℝ))/n := by
  have hn:0<n := by omega
  let A : ℝ:=n.choose (k-1)
  let B : ℝ:=n.choose k
  let C : ℝ:=(n-1).choose (k-1)
  let D : ℝ:=(n-k+1:ℕ)
  have hA:0<A := by dsimp [A];exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ n)
  have hB:0<B := by dsimp [B];exact_mod_cast Nat.choose_pos hkn
  have hC:0<C := by dsimp [C];exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ n-1)
  have hD:0<D := by dsimp [D];positivity
  have h1 : C*n=A*D := by
    have H:=Nat.choose_mul_succ_eq (n-1) (k-1)
    rw [show n-1+1=n by omega,show n-(k-1)=n-k+1 by omega] at H
    dsimp [A,C,D];exact_mod_cast H
  have h2 : C*n=B*k := by
    have H:=Nat.add_one_mul_choose_eq (n-1) (k-1)
    rw [show n-1+1=n by omega,show k-1+1=k by omega] at H
    dsimp [B,C]
    exact_mod_cast (show (n-1).choose (k-1)*n=n.choose k*k by simpa [Nat.mul_comm] using H)
  change C/(Real.sqrt A*Real.sqrt B)=Real.sqrt ((k:ℝ)*D)/n
  have hAB : 0<Real.sqrt A*Real.sqrt B := by positivity
  have hnR : 0<(n:ℝ) := by positivity
  apply (div_eq_div_iff hAB.ne' hnR.ne').mpr
  have hsq : (C*n)^2 = (Real.sqrt ((k:ℝ)*D)*(Real.sqrt A*Real.sqrt B))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)*D)]
    rw [mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hB.le]
    calc C^2*(n:ℝ)^2=(C*n)*(C*n) := by ring
      _=(A*D)*(B*k) := congrArg₂ (· * ·) h1 h2
      _=_ := by ring
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  rw [abs_of_nonneg (show 0 ≤ C*(n:ℝ) by positivity), abs_of_nonneg (show 0 ≤ Real.sqrt ((k:ℝ)*D)*(Real.sqrt A*Real.sqrt B) by positivity)] at he
  exact he

theorem symLevel_adjacent {n k:ℕ} (a:Fin n→ℝ) (hk:0 < k) (hkn:k ≤ n) :
    cubeMean (fun x:Cube n=>symLevel (k-1) x*symLevel k x*linearWalsh a x)=
      Real.sqrt ((k:ℝ)*((n-k+1:ℕ):ℝ))/n*(∑ i:Fin n,a i) := by
  have he : (fun x:Cube n=>symLevel (k-1) x*symLevel k x*linearWalsh a x)=
      fun x=>((Real.sqrt (n.choose (k-1):ℝ))⁻¹*(Real.sqrt (n.choose k:ℝ))⁻¹)*
        (layerSynthesis (k-1) (fun _=>1) x*layerSynthesis k (fun _=>1) x*linearWalsh a x) := by
    funext x; unfold symLevel; ring
  rw [he,mean_smul,symLevel_raw_adjacent a hk,←choose_adjacent_sqrt hk hkn]
  ring
end R572
