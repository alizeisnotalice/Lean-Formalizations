module
public import R572.ActualSquareTest
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def layer (n k:ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter (fun S=>S.card=k)
def layerSynthesis {n:ℕ} (k:ℕ) (c:Finset (Fin n)→ℝ) (x:Cube n) : ℝ :=
  ∑ S∈layer n k,c S*walsh S x
def layerEnergy {n:ℕ} (k:ℕ) (c:Finset (Fin n)→ℝ) : ℝ :=
  ∑ S∈layer n k,c S^2
def aProd {n:ℕ} (a:Fin n→ℝ) (S:Finset (Fin n)) : ℝ := ∏ i∈S,a i

theorem layer_mem {n k:ℕ} (S:Finset (Fin n)) : S∈layer n k↔S.card=k := by simp [layer]
theorem layer_eq_powersetCard (n k:ℕ) : layer n k=Finset.powersetCard k (Finset.univ:Finset (Fin n)) := by
  ext S; simp [layer,Finset.mem_powersetCard]
theorem layer_card (n k:ℕ) : (layer n k).card=Nat.choose n k := by rw [layer_eq_powersetCard,Finset.card_powersetCard]; simp
theorem layer_nonempty {n k:ℕ} (hk:k≤n) : (layer n k).Nonempty := by
  rw [←Finset.card_pos,layer_card]; exact Nat.choose_pos hk
theorem layerEnergy_pos {n k:ℕ} (hk:k≤n) {c:Finset (Fin n)→ℝ}
    (hc:∀ S∈layer n k, c S≠0) : 0<layerEnergy k c := by
  obtain ⟨S,hS⟩:=layer_nonempty hk
  exact (sq_pos_of_ne_zero (hc S hS)).trans_le (Finset.single_le_sum (f:=fun T=>c T^2) (fun T _=>sq_nonneg _) hS)
theorem aProd_pos {n:ℕ} {a:Fin n→ℝ} (ha:∀ i,0<a i) (S:Finset (Fin n)) : 0<aProd a S :=
  Finset.prod_pos (fun i _=>ha i)

theorem layerSynthesis_coeff {n k:ℕ} (c:Finset (Fin n)→ℝ) (S:Finset (Fin n)) :
    coeff (layerSynthesis k c) S=if S.card=k then c S else 0 := by
  unfold layerSynthesis
  rw [coeff_linearity_sum]
  simp_rw [coeff_linearity_smul,coeff_walsh,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  simp [layer_mem]

theorem layerSynthesis_degree {n k:ℕ} (c:Finset (Fin n)→ℝ) : degreeLE k (layerSynthesis k c) := by
  apply (degreeLE_iff_coeff _).mpr
  intro S hS
  rw [layerSynthesis_coeff,if_neg (by omega)]

theorem layerSynthesis_inner {n j k:ℕ} (c d:Finset (Fin n)→ℝ) :
    cubeMean (fun x=>layerSynthesis j c x*layerSynthesis k d x)=
      if j=k then ∑ S∈layer n j,c S*d S else 0 := by
  rw [mean_mul_parseval]
  simp_rw [layerSynthesis_coeff]
  by_cases h:j=k
  · subst k
    rw [if_pos rfl]
    unfold layer
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hS
    split_ifs <;> simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro S hS
    by_cases H:S.card=j
    · simp [H,h]
    · simp [H]
theorem layerSynthesis_sq {n k:ℕ} (c:Finset (Fin n)→ℝ) :
    cubeMean (fun x=>layerSynthesis k c x^2)=layerEnergy k c := by
  simp_rw [pow_two,layerSynthesis_inner]
  simp [layerEnergy,pow_two]

theorem coeff_mul_sigma {n:ℕ} (g:Cube n→ℝ) (i:Fin n) (T:Finset (Fin n)) :
    coeff (fun x=>g x*sigma i x) T=coeff g (symmDiff T {i}) := by
  unfold coeff
  congr 1
  funext x
  rw [←walsh_mul,walsh_singleton]
  ring

theorem symmDiff_singleton_eq {n:ℕ} (T:Finset (Fin n)) (i:Fin n) :
    symmDiff T {i}=if i∈T then T.erase i else insert i T := by
  ext z
  by_cases hi:i∈T <;> by_cases hz:z=i <;> simp [Finset.mem_symmDiff,hi,hz] <;> tauto

theorem symmDiff_singleton_card {n:ℕ} (T:Finset (Fin n)) (i:Fin n) :
    (symmDiff T {i}).card=if i∈T then T.card-1 else T.card+1 := by
  rw [symmDiff_singleton_eq]
  by_cases hi:i∈T <;> simp [hi,Finset.card_erase_of_mem,Finset.card_insert_of_notMem]

theorem layer_shift_inner {n j k:ℕ} (c d:Finset (Fin n)→ℝ) (a:Fin n→ℝ) :
    cubeMean (fun x=>layerSynthesis j c x*layerSynthesis k d x*linearWalsh a x)=
      ∑ T∈layer n k,∑ i:Fin n,
        if (symmDiff T {i}).card=j then a i*d T*c (symmDiff T {i}) else 0 := by
  unfold linearWalsh
  simp_rw [Finset.mul_sum]
  rw [mean_sum]
  have he (i:Fin n) : (fun x=>layerSynthesis j c x*layerSynthesis k d x*(a i*sigma i x))=
      (fun x=>a i*(layerSynthesis k d x*(layerSynthesis j c x*sigma i x))) := by funext x; ring
  simp_rw [he,mean_smul,mean_mul_parseval,layerSynthesis_coeff,coeff_mul_sigma,layerSynthesis_coeff]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold layer
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T hT
  by_cases h:T.card=k
  · simp only [if_pos h]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h' : (symmDiff T {i}).card=j <;> simp [h,h',mul_assoc]
  · simp [h]

theorem layer_shift_same_zero {n k:ℕ} (c d:Finset (Fin n)→ℝ) (a:Fin n→ℝ) :
    cubeMean (fun x=>layerSynthesis k c x*layerSynthesis k d x*linearWalsh a x)=0 := by
  rw [layer_shift_inner]
  apply Finset.sum_eq_zero
  intro T hT
  apply Finset.sum_eq_zero
  intro i hi
  have hcard: T.card=k := (layer_mem _).mp hT
  rw [symmDiff_singleton_card]
  by_cases h:i∈T
  · have hpos:=Finset.card_pos.mpr ⟨i,h⟩
    simp [h,hcard,show k-1≠k by omega]
  · simp [h,hcard]

theorem layer_shift_adjacent {n k:ℕ} (c d:Finset (Fin n)→ℝ) (a:Fin n→ℝ) (hk:0<k) :
    cubeMean (fun x=>layerSynthesis (k-1) c x*layerSynthesis k d x*linearWalsh a x)=
      ∑ T∈layer n k,∑ i∈T,a i*d T*c (T.erase i) := by
  rw [layer_shift_inner]
  apply Finset.sum_congr rfl
  intro T hT
  have he : Finset.univ.filter (fun i:Fin n=>i∈T)=T := by ext i; simp
  calc
    _ = ∑ i:Fin n,if i∈T then a i*d T*c (T.erase i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hcard: T.card=k := (layer_mem _).mp hT
      rw [symmDiff_singleton_eq]
      by_cases h:i∈T <;> simp [h,Finset.card_erase_of_mem,Finset.card_insert_of_notMem,hcard,show k+1≠k-1 by omega]
    _ = _ := by rw [←Finset.sum_filter, he]
end R572
