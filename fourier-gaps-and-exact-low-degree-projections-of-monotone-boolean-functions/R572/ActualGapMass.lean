module
public import R572.ActualAffineProjection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def highMass {n:ℕ} (f:BoolFunction n) (d:ℕ) : ℝ :=
  ∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>d<S.card),coeff (signReal f) S^2

theorem sum_singleton_layer {n:ℕ} (h:Finset (Fin n)→ℝ) :
    (∑ S∈layer n 1,h S)=∑ i:Fin n,h {i} := by
  symm
  refine Finset.sum_bij (fun i _=>{i}) ?_ ?_ ?_ ?_
  · intro i hi; simp [layer]
  · intro i hi j hj h;simpa using h
  · intro S hS; obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp ((layer_mem S).mp hS);exact ⟨i,Finset.mem_univ i,rfl⟩
  · simp

theorem highMass_eq {n d:ℕ} {f:BoolFunction n} (hf:Monotone f) (hd:1 ≤ d) (hg:gap f d) :
    highMass f d=1-(cubeMean (signReal f))^2-∑ i:Fin n,influence f i^2 := by
  have he:=signReal_energy f
  have hp : (∑ S:Finset (Fin n),coeff (signReal f) S^2)=
      (cubeMean (signReal f))^2+(∑ i:Fin n,influence f i^2)+highMass f d := by
    simp_rw [influence_coeff hf]
    rw [←sum_singleton_layer (fun S=>coeff (signReal f) S^2)]
    unfold highMass layer
    rw [Finset.sum_filter,Finset.sum_filter]
    have h0 : (cubeMean (signReal f))^2=∑ S:Finset (Fin n),if S=∅ then coeff (signReal f) S^2 else 0 := by
      rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),coeff_empty]
    rw [h0,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hEmpty:S=∅
    · subst S; simp [hd]
    · have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      by_cases hOne:S.card=1
      · simp [hEmpty,hOne,not_lt_of_ge hd]
      · by_cases hHigh:d<S.card
        · simp [hEmpty,hOne,hHigh]
        · simp [hEmpty,hOne,hHigh,hg S (by omega) (by omega)]
  linarith

theorem highMass_influence_omit {n d:ℕ} {f:BoolFunction n} (i:Fin n) :
    (d:ℝ)*highMass f d ≤ ∑ j∈Finset.univ.erase i,influence f j := by
  unfold highMass
  rw [Finset.mul_sum]
  simp_rw [influence_spectral,Finset.sum_filter]
  rw [Finset.sum_comm]
  have hR : (∑ S:Finset (Fin n),∑ j∈Finset.univ.erase i,if j∈S then coeff (signReal f) S^2 else 0) =
      ∑ S:Finset (Fin n),((S.erase i).card:ℝ)*coeff (signReal f) S^2 := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [←Finset.sum_filter]
    have hs : (Finset.univ.erase i).filter (fun j=>j∈S)=S.erase i := by ext j;simp
    rw [hs,Finset.sum_const,nsmul_eq_mul]
  rw [hR]
  apply Finset.sum_le_sum
  intro S hS
  by_cases hd:d<S.card
  · rw [if_pos hd]
    have hCard : d ≤ (S.erase i).card := by
      by_cases hi:i∈S
      · rw [Finset.card_erase_of_mem hi];omega
      · rw [Finset.erase_eq_of_notMem hi];omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (sq_nonneg _)
  · simp [hd];positivity

theorem highMass_influence {n d:ℕ} (f:BoolFunction n) :
    ((d+1:ℕ):ℝ)*highMass f d ≤ totalInfluence f := by
  rw [totalInfluence_spectral]
  unfold highMass
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S hS
  by_cases h:d<S.card
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [h];positivity

theorem totalInfluence_ge_one {n:ℕ} (f:BoolFunction n) (hb:balanced f) : 1 ≤ totalInfluence f := by
  rw [totalInfluence_spectral,←signReal_energy f]
  have hzero : coeff (signReal f) ∅=0 := by
    rw [coeff_empty]
    unfold signReal
    rw [mean_sub,mean_smul,mean_const,show cubeMean (boolReal f)=1/2 from hb]
    norm_num
  apply Finset.sum_le_sum
  intro S hS
  by_cases he:S=∅
  · simp [he,hzero]
  · have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    calc coeff (signReal f) S^2=1*coeff (signReal f) S^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _)
end R572
