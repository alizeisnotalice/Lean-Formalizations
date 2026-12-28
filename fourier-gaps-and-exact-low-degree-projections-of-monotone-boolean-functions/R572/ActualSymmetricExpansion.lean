module
public import R572.ActualLayerPolynomial
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def symmetricCoeff {n:ℕ} (P:Cube n→ℝ) (k:ℕ) : ℝ :=
  cubeMean (fun x=>P x*symLevel k x)

theorem symmetricCoeff_extract {n:ℕ} {P:Cube n→ℝ} (hP:invariantPerm P) (S:Finset (Fin n)) :
    symmetricCoeff P S.card=Real.sqrt (n.choose S.card:ℝ)*coeff P S := by
  unfold symmetricCoeff
  rw [mean_mul_parseval]
  simp_rw [symLevel_coeff,mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  change (∑ T∈layer n S.card,coeff P T*(Real.sqrt (n.choose S.card:ℝ))⁻¹)=_
  have he : ∀ T∈layer n S.card,coeff P T=coeff P S :=
    fun T hT=>invariant_coeff_same_card hP ((layer_mem T).mp hT)
  have he' : (∑ T∈layer n S.card,coeff P T*(Real.sqrt (n.choose S.card:ℝ))⁻¹)=
       ∑ _∈layer n S.card,coeff P S*(Real.sqrt (n.choose S.card:ℝ))⁻¹ :=
    Finset.sum_congr rfl fun T hT=>by rw [he T hT]
  rw [he',Finset.sum_const,nsmul_eq_mul,layer_card]
  have hn:S.card ≤ n := by simpa using Finset.card_le_univ S
  have hC:0 < (n.choose S.card:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hS:=Real.sq_sqrt hC.le
  have hPos:0 < Real.sqrt (n.choose S.card:ℝ) := Real.sqrt_pos.mpr hC
  field_simp
  rw [hS];ring

theorem symmetricCoeff_bound {n k:ℕ} (P:Cube n→ℝ) (hk:k ≤ n) :
    |symmetricCoeff P k| ≤ cubeL2 P := by
  have hnorm : cubeMean (fun x:Cube n=>symLevel k x^2)=1 := by
    simp_rw [pow_two]
    rw [symLevel_inner hk hk];simp
  have h1:=cube_mean_cauchy_schwarz P (symLevel k)
  rw [hnorm,Real.sqrt_one,mul_one] at h1
  have h2:=cube_mean_cauchy_schwarz (fun x=> (-1:ℝ)*P x) (symLevel k)
  rw [hnorm,Real.sqrt_one,mul_one] at h2
  have hE : (fun x=>((-1:ℝ)*P x)^2)=fun x=>P x^2 := by funext x;ring
  have hE' : (fun x=>(-1:ℝ)*P x*symLevel k x)=fun x=>(-1:ℝ)*(P x*symLevel k x) := by funext x;ring
  rw [hE,hE',mean_smul,neg_one_mul] at h2
  unfold symmetricCoeff cubeL2
  apply abs_le.mpr
  exact ⟨by linarith [h2],h1⟩

theorem symmetric_expansion {n d:ℕ} {P:Cube n→ℝ} (hP:invariantPerm P) (hD:degreeLE d P) :
    P=fun x=>∑ k∈Finset.range (d+1),symmetricCoeff P k*symLevel k x := by
  apply coeff_unique
  intro S
  rw [coeff_linearity_sum]
  simp_rw [coeff_linearity_smul,symLevel_coeff,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases h:S.card ≤ d
  · have hR:S.card∈Finset.range (d+1) := by simp [h]
    rw [if_pos hR,symmetricCoeff_extract hP]
    have hc : (Real.sqrt (n.choose S.card:ℝ))≠0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by simpa using Finset.card_le_univ S))).ne'
    field_simp
  · have hR:S.card∉Finset.range (d+1) := by simp [h]
    rw [if_neg hR,(degreeLE_iff_coeff _).mp hD S (by omega)]

end R572
