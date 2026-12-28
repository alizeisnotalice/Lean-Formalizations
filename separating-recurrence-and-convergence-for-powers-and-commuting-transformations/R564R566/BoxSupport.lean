module
public import R564R566.BoxProduct
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

theorem lawCoeff_map_support (f : ℤ→ℤ) (a : IntWeights) {z : ℤ}
    (hz : (AddMonoidAlgebra.mapDomain f a).coeff z≠0) :
    ∃ y∈a.coeff.support,f y=z := by
  classical
  by_contra hn
  apply hz
  rw [←AddMonoidAlgebra.sum_coeff_single a,AddMonoidAlgebra.mapDomain_sum]
  simp_rw [AddMonoidAlgebra.mapDomain_single]
  unfold Finsupp.sum
  rw [AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  apply sum_eq_zero
  intro i hi
  have hh : z≠f i := fun he=>hn ⟨i,hi,he.symm⟩
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,if_neg hh]

theorem scaledLaw_support (c : ℤ) (a : IntWeights) {z : ℤ} (hz : (scaledLaw c a).coeff z≠0) :
    ∃ y,(a.coeff y)≠0 ∧ z=c*y := by
  rw [scaledLaw_def] at hz
  obtain ⟨y,hy,he⟩:=lawCoeff_map_support _ _ hz
  exact ⟨y,Finsupp.mem_support_iff.mp hy,he.symm⟩

theorem uniformIntLaw_support {H : ℕ} {z : ℤ} (hz:(uniformIntLaw H).coeff z≠0) : 1≤z ∧ z≤(H:ℤ) := by
  rw [uniformIntLaw_coeff] at hz
  split at hz <;> simp_all

theorem dirac_support {z w : ℤ} (h:(intDirac w).coeff z≠0) : z=w := by
  unfold intDirac at h
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at h
  split at h <;> simp_all

theorem box_product_support {α : Type*} (S : Finset α) (c : α→ℤ) (a : α→IntWeights)
    {z : ℤ} (hz : (∏ i∈S,scaledLaw (c i) (a i)).coeff z≠0) :
    ∃ b : α→ℤ,(∀ i∈S,(a i).coeff (b i)≠0) ∧ z=∑i∈S,c i*b i := by
  classical
  obtain ⟨w,hw,he⟩:=lawCoeff_prod_support _ _ hz
  have hh : ∀ i : α,∃ b:ℤ,i∈S → (a i).coeff b≠0 ∧ w i=c i*b := by
    intro i
    by_cases hi : i∈S
    · obtain ⟨b,hb,hEq⟩ := scaledLaw_support _ _ (hw i hi)
      exact ⟨b,fun _=>⟨hb,hEq⟩⟩
    · exact ⟨0,fun hn=>False.elim (hi hn)⟩
  choose b hb using hh
  exact ⟨b,fun i hi=>(hb i hi).1,he.trans (sum_congr rfl (fun i hi=>(hb i hi).2))⟩

theorem lawL1_shift_mul (h : ℤ) (a b : IntWeights) (hb : IsFiniteProb b) :
    lawL1 (lawTranslate h (a*b)-a*b)≤lawL1 (lawTranslate h a-a) := by
  rw [show lawTranslate h (a*b)=lawTranslate h a*b by simp only [lawTranslate,mul_assoc],←sub_mul]
  exact (lawL1_mul _ _).trans_eq (by rw [lawL1_prob hb,mul_one])

theorem arbitrary_box_absorption {α : Type*} (S T : Finset α) (hst : S⊆T) (c : α→ℤ)
    (H B : α→ℕ) (a : α→IntWeights) (hH : ∀i∈T,0<H i)
    (ha : ∀i∈S,∀b:ℤ,(a i).coeff b≠0→|(b:ℝ)|≤(B i:ℝ))
    (z : ℤ) (hz : (∏ i∈S,scaledLaw (c i) (a i)).coeff z≠0) :
    lawL1 (lawTranslate z (∏ i∈T,scaledLaw (c i) (uniformIntLaw (H i))) -
      (∏ i∈T,scaledLaw (c i) (uniformIntLaw (H i)))) ≤∑i∈S,2*(B i:ℝ)/(H i:ℝ) := by
  classical
  obtain ⟨b,hb,he⟩:=box_product_support S c a hz
  let b' : α→ℤ := fun i=>if i∈S then b i else 0
  have hh : (∑i∈T,c i*b' i)=z := by
    rw [he]
    calc
      _ = ∑i∈S,c i*b' i := (sum_subset hst (fun i hi hn=>by simp [b',hn])).symm
      _ = _ := sum_congr rfl (fun i hi=>by simp [b',hi])
  rw [←hh]
  refine (productLaw_shift T H c b' hH).trans ?_
  have hzero : (∑i∈T,2*|(b' i:ℝ)|/(H i:ℝ)) = ∑i∈S,2*|(b' i:ℝ)|/(H i:ℝ) :=
    (sum_subset hst (fun i hi hn=>by simp [b',hn])).symm
  rw [hzero]
  apply sum_le_sum; intro i hi
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (by simpa [b',hi] using ha i hi (b i) (hb i hi)) (by norm_num)

end PTZ.R564R566
