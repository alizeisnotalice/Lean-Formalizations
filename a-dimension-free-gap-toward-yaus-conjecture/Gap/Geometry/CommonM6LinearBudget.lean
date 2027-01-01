module

public import Gap.Geometry.CommonM6ComponentBudgets

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_m6_mass_le (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s) (K : ι → ℝ)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i) :
    (X.law univ).toReal ≤ ∑ i ∈ X.indices,X.c i*((X.component i).M^2*K i) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (X.law_mass_sq_budget hs.le)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi => mul_nonneg (X.positive i hi).le
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))] at h
  exact h.trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK i hi) (sq_nonneg _)) (X.positive i hi).le)

set_option maxHeartbeats 1800000 in
theorem common_m6_linear_budget (X : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {a b M₀ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (D : ℝ≥0) (K : ι → ℝ)
    (hK : ∀ i ∈ X.indices, ‖weightedH2Value p (X.component i).q‖^2 ≤ K i)
    (hDef : ∀ i ∈ X.indices, (∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n) ≤ s*K i) :
    commonM6LinearCost X a b M₀ D K ≤
      s*(∑ i ∈ X.indices,X.c i*(commonM6LinearCoeff a b M₀ D (X.component i).ε (X.component i).M*K i)) := by
  let R := commonCutoffNearCoeff (96*b)+angularCutoffFarCoeff (96*b)
  let L := commonBandLength (a/4) (96*b)
  let P := commonPositivePrimitiveConstant (a/4) (96*b)
  let Q := commonCutoffErrorConstant (96*b) (D:ℝ)
  let O i := (X.component i).M^2*K i
  let J i := (8*Real.exp 2/(X.component i).ε)*O i
  let S := ∑ i ∈ X.indices,X.c i*O i
  let U := commonStressVariationBudget X K
  have hb := ha.trans_le hab
  have hca : 0 < a/4 := by positivity
  have hbC : a/4 ≤ 96*b := by linarith only [hab,hb]
  have hR : 0 ≤ R := by unfold R commonCutoffNearCoeff angularCutoffFarCoeff bandHeatConstant; positivity
  have hL : 0 ≤ L := commonBandLength_nonneg hca hbC
  have hMass : (X.law univ).toReal ≤ S := common_m6_mass_le X hs K hK
  have hJ : (∑ i ∈ X.indices,X.c i*(X.component i).M^2*
      ∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n) ≤ s*S := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hDef i hi) (mul_nonneg (X.positive i hi).le (sq_nonneg (X.component i).M))
    exact h.trans_eq (by unfold O; ring)
  have hK' : (∑ i ∈ X.indices,X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2)) ≤ S :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK i hi) (sq_nonneg _)) (X.positive i hi).le
  have hU : U = ∑ i ∈ X.indices,X.c i*J i := by
    unfold U commonStressVariationBudget
    apply Finset.sum_congr rfl
    intro i hi
    unfold J O
    ring
  have hRes : commonM6LinearCost X a b M₀ D K ≤
      R*s*S+L*M₀*(s*S)+P*s*U+Q*s*S/3+4*b*s*1*L*S := by
    change R*s*(X.law univ).toReal+L*M₀*(∑ i ∈ X.indices,X.c i*(X.component i).M^2*
      ∫ x,chargeDefectDensity ρ (weightedH2Value p (X.component i).q) A x ∂round n)+
      P*s*U+Q*s*S/3+4*b*s*1*L*(∑ i ∈ X.indices,X.c i*((X.component i).M^2*‖weightedH2Value p (X.component i).q‖^2)) ≤ _
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hMass (mul_nonneg hR hs.le)) (mul_le_mul_of_nonneg_left hJ (mul_nonneg hL hM₀)))
      le_rfl) le_rfl) (mul_le_mul_of_nonneg_left hK' (by positivity))
  refine hRes.trans_eq ?_
  rw [hU]
  unfold S
  simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [commonM6LinearCoeff,J,O,R,L,P,Q]
  ring

end YauGap.Geometry
