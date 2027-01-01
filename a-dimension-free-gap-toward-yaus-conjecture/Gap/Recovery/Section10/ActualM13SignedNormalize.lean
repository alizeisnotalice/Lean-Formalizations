module
public import Gap.Recovery.Section10.ActualM13MassBudget
public import Gap.Angular.CommonShortSignedBudget

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Set Moving Endpoint Selection Recovery Comparison Heat Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Pay every signed W20 term other than the first mixed gradient by
the actual same-row component budget. -/
theorem actual_m13_signed_normalize (Q : CommonPhysicalSources hn p pair s ι)
    {c C T M K₀ : ℝ}(B : Transport.Range Q c C T)
    {D : ℝ≥0}{D₃ D₀:ι→ℝ}{y:ι→RoundDomain n}{K:ι→ℝ}
    (hBud : CommonM6Budget Q (4*c) (C/96) T M D D₃ D₀ y K K₀) :
    let N:=commonBandLength c C*M*(∑ i∈Q.indices,Q.c i*((Q.component i).M^2*
      ∫x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x∂round n))
    let X:=commonPositivePrimitiveConstant c C*s*commonStressVariationBudget Q K+
      commonCutoffErrorConstant C (D:ℝ)*s*commonWeightEnergyBudget Q K/3
    let Z:=commonCutoffNearCoeff C*s*(Q.law univ).toReal
    let Y:=commonPositivePrimitiveConstant c C*s*(Q.law univ).toReal
    Z+N+X+Y≤(1+commonPositivePrimitiveConstant c C)*s*K₀ := by
  intro N X Z Y
  obtain ⟨hM,hF,hR,hM',hF',hR',hMass⟩:=actual_m13_mass_fisher Q B.hs hBud.time
  have hC:=B.hc.trans_le B.hcc
  have hs:=B.hs.le
  have hP:0≤commonPositivePrimitiveConstant c C:=by
    unfold commonPositivePrimitiveConstant
    positivity [commonGaussianOccupationConstant_nonneg B.hc B.hcc]
  have hY : Y≤commonPositivePrimitiveConstant c C*s*K₀:=by
    unfold Y
    rw [hMass]
    exact mul_le_mul_of_nonneg_left hM' (mul_nonneg hP hs)
  have h := hBud.linear
  unfold commonM6LinearCost commonW20FirstBudget at h
  rw [show 4*c/4=c by ring,show 96*(C/96)=C by ring] at h
  have hExtra : 0≤4*(C/96)*s*1*commonBandLength c C*
      (∑ i∈Q.indices,Q.c i*((Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)) := by
    have hL:=commonBandLength_nonneg B.hc B.hcc
    have hSum:0≤∑ i∈Q.indices,Q.c i*((Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2) :=
      Finset.sum_nonneg fun i hi=>mul_nonneg (Q.positive i hi).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    positivity
  have hFar : 0≤angularCutoffFarCoeff C*s*(Q.law univ).toReal:=by unfold angularCutoffFarCoeff; positivity
  have hsum : (∑ i∈Q.indices,Q.c i*(Q.component i).M^2*(∫x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x∂round n)) =
      ∑ i∈Q.indices,Q.c i*((Q.component i).M^2*∫x,chargeDefectDensity ρ (weightedH2Value p (Q.component i).q) A x∂round n) := by
    apply Finset.sum_congr rfl; intro i hi; ring
  rw [hsum] at h
  simp only [add_mul] at h ⊢
  unfold Z N X
  linarith only [h,hY,hExtra,hFar]

end YauGap.Geometry
