module

public import Gap.Geometry.CommonM6LinearBudget

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_m6_fisher_mass_bounds (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (K : ι → ℝ)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hF : ∀ i ∈ X.indices, (∫ x,componentFisherBase (X.component i) x ∂weighted ρ) ≤ 145*(X.component i).M^2*K i) :
    let W := ∑ i ∈ X.indices,X.c i*((X.component i).M^2*K i)
    (∫ x,X.weight x ∂weighted ρ) ≤ W ∧
      (∑ i ∈ X.indices,X.c i*(∫ x,componentFisherBase (X.component i) x ∂weighted ρ)) ≤ 145*W ∧
      (∫ x,commonFisherBase X x ∂weighted ρ) ≤ 145*W := by
  intro W
  have hMass := common_m6_mass_le X hs K hK
  rw [common_law_univ_eq_mass X hs,ENNReal.toReal_ofReal (integral_nonneg (X.weight_bounded hs.le).1)] at hMass
  have hFish : (∑ i ∈ X.indices,X.c i*(∫ x,componentFisherBase (X.component i) x ∂weighted ρ)) ≤ 145*W := by
    unfold W
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hF i hi) (X.positive i hi).le).trans_eq (by ring)
  exact ⟨hMass,hFish,(common_fisher_base_budget X hs).2.trans hFish⟩

theorem common_m6_time_budget (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (K : ι → ℝ)
    (hε₁ : ∀ i ∈ X.indices, (X.component i).ε ≤ 1)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hF : ∀ i ∈ X.indices, (∫ x,componentFisherBase (X.component i) x ∂weighted ρ) ≤ 145*(X.component i).M^2*K i) :
    commonTimeErrorMass X ≤ ∑ i ∈ X.indices,X.c i*(commonM6TimeCoeff (X.component i).ε (X.component i).M*K i) := by
  let W := ∑ i ∈ X.indices,X.c i*((X.component i).M^2*K i)
  let E := ∑ i ∈ X.indices,X.c i*(commonAuxiliaryCorrectionCoeff (X.component i).ε*((X.component i).M^2*K i))
  have hU : X.U ≤ 1 := by
    obtain ⟨i,hi,_⟩ := X.nontrivial
    have htime := X.within_times i hi
    have hε := (X.component i).ε_pos
    exact htime.trans ((div_le_div_of_nonneg_right (pow_le_one₀ hε.le (hε₁ i hi)) (by norm_num)).trans (by norm_num))
  have hU' : 1+X.U^4 ≤ 2 := by have h := pow_le_one₀ X.U_pos.le hU (n := 4); linarith only [h]
  obtain ⟨hMass,_,hFish⟩ := common_m6_fisher_mass_bounds X hs K hK hF
  have hN := commonCorrectionMass_nonneg X
  have hE : commonCorrectionMass X ≤ E := by
    unfold commonCorrectionMass E
    apply Finset.sum_le_sum
    intro i hi
    have hCoeff : 0 ≤ commonAuxiliaryCorrectionCoeff (X.component i).ε := by
      unfold commonAuxiliaryCorrectionCoeff
      positivity
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK i hi)
      (mul_nonneg hCoeff (sq_nonneg _))) (X.positive i hi).le).trans_eq (by ring)
  have hE' := (mul_le_mul_of_nonneg_right hU' hN).trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  unfold commonTimeErrorMass
  refine (add_le_add (add_le_add hMass hFish) hE').trans_eq ?_
  change W+145*W+2*E = _
  unfold W E
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold commonM6TimeCoeff
  ring

end YauGap.Geometry
