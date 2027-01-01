module

public import Gap.Geometry.CommonPositiveM5
public import Gap.Geometry.CommonM6MassCosts

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM5MassCoeff (ε M : ℝ) :=
  (145+8*Real.exp 2/ε+commonAuxiliaryCorrectionCoeff ε)*M^2

theorem commonM5MassCoeff_nonneg {ε M : ℝ} (hε : 0 < ε) :
    0 ≤ commonM5MassCoeff ε M := by unfold commonM5MassCoeff commonAuxiliaryCorrectionCoeff; positivity

theorem actual_common_positive_M5_mass (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (K : ι → ℝ)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ X.indices, (∫ x,⟪A x (roundH2Gradient (X.component i).u x),
      roundH2Gradient (X.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {K₀ : ℝ} (hSum : (∑ i ∈ X.indices,X.c i*(commonM5MassCoeff (X.component i).ε (X.component i).M*K i)) ≤ K₀) :
    ((∫ x,commonFisherBase X x ∂weighted ρ)+(∫ x,|commonStressSource X x| ∂weighted ρ)) ≤ K₀ ∧
    (∀ t ∈ Ioc 0 X.U, (∫ x,X.correction t x ∂weighted ρ) ≤ K₀*t^4) := by
  let O i := X.component i
  have hKi (i : ι) (hi : i ∈ X.indices) : 0 ≤ K i := (sq_nonneg _).trans (hK i hi)
  have hF (i : ι) (hi : i ∈ X.indices) :
      (∫ x,componentFisherBase (O i) x ∂weighted ρ) ≤ 145*(O i).M^2*K i := by
    let o := O i
    have hU := commonComponent_value_bound X hs.le i
    have hi₁ : Integrable o.weight (weighted ρ) := obstacleWeight_integrable p pair o.u o.b o.M hU
    have hi₂ := obstacleRelativeEnergy_integrable p pair o.u o.b o.M hU
    obtain ⟨_,hW,hE',_⟩ := actual_obstacle_mass_budget hn p pair hs o.ε_pos o.b_nonneg o.M_nonneg
      o.u o.q o.source_bound (hK i hi) o.obstacle_eq (hE i hi)
    change (∫ x,o.weight x ∂weighted ρ) ≤ _ at hW
    change (∫ x,componentFisherBase o x ∂weighted ρ) ≤ _
    unfold componentFisherBase
    rw [integral_add hi₁ hi₂]
    linarith only [hW,hE']
  have hF' := (common_fisher_base_budget X hs).2.trans
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hF i hi) (X.positive i hi).le)
  have hV := commonStressSource_variation X hs K hK hE
  have hAux (i : ι) : 0 ≤ commonAuxiliaryCorrectionCoeff (O i).ε := by
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  refine ⟨(add_le_add hF' hV).trans ?_,?_⟩
  · refine le_trans ?_ hSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hN := mul_nonneg (X.positive i hi).le (mul_nonneg (hAux i)
      (mul_nonneg (sq_nonneg (O i).M) (hKi i hi)))
    unfold O at *
    unfold commonM5MassCoeff
    nlinarith only [hN]
  · intro t ht
    refine (X.correction_integral_bound ht).2.2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.1.le _))
    refine le_trans ?_ hSum
    apply Finset.sum_le_sum
    intro i hi
    have hC : (commonAuxiliaryCorrectionCoeff (O i).ε)*(O i).M^2 ≤ commonM5MassCoeff (O i).ε (O i).M := by
      unfold commonM5MassCoeff
      have hQ : 0 ≤ (145:ℝ)+8*Real.exp 2/(O i).ε := by have := (O i).ε_pos; positivity
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hK i hi)
      (mul_nonneg (hAux i) (sq_nonneg _))).trans (mul_le_mul_of_nonneg_right hC (hKi i hi)))
      (X.positive i hi).le

end YauGap.Geometry
