module

public import Gap.Angular.WeakChargeSampledAngle
public import Gap.Angular.WeakComplexAngularEnergy
public import Gap.Angular.WeakChargeUniformBound

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {ρ f : Amb n → ℝ} {A : Amb n → End n}

/-- The literal angular-energy identity for arbitrary square-integrable
real input, with the sampled two-angle rotation law and the actual
centered Poisson graph. -/
theorem lemma_6_3_weak (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} (hf : Measurable f) (hG : G =ᵐ[round n] f) :
    let F := weakChargeLoad h G
    let u := (centeredRoundPoisson hn F).val
    let Z := weakChargeCorrected hn h G
    let μ := ∫ x, f x ∂weighted ρ
    (∫ x, roundH2Value u x ∂round n) = 0 ∧
    (roundH2D n u =ᵐ[round n] fun x ↦ ρ x*f x-μ) ∧
      ∀ t : ℝ, ∀ ht : 0 < t,
        let J := roundPrimitiveGraphMap hn ht.le F
        RoundNormal.angularI n hn ρ A t (f ∘ radial n) (f ∘ radial n) =
          normalDefect ρ A f +
            (‖Z‖^2-angularTensorPair (tensorHeatLaw n hn t.toNNReal) Z Z) -
            2 * weakChargeMixed h G J +
            ⟪F,roundH2Value J⟫_ℝ - t * μ^2 := by
  let F := weakChargeLoad h G
  let u := centeredRoundPoisson hn F
  let μ := ∫ x, f x ∂weighted ρ
  have hU : lpMean (round n) (roundH2Value u.val) = 0 := u.property
  have hM : lpMean (round n) F = μ := by
    rw [lpMean_ae_eq _ _ (weakCharge_representatives h hG).1]
    exact (weighted_integral_eq_mul h f).symm
  refine ⟨(lpMean_ae_eq _ _ (EventuallyEq.rfl : roundH2Value u.val =ᵐ[round n] roundH2Value u.val)).symm.trans hU,
    ?_,?_⟩
  · rw [centeredRoundPoisson_D]
    change centerRoundLoad n F =ᵐ[round n] fun x ↦ ρ x*f x-μ
    have hEq := centerRoundLoad_ae F (weakCharge_representatives h hG).1
    simpa only [Pi.mul_apply,← weighted_integral_eq_mul h f] using hEq
  · intro t ht
    have hI : weakChargeAngular hn h t.toNNReal G =
        RoundNormal.angularI n hn ρ A t (f ∘ radial n) (f ∘ radial n) :=
      weakChargeAngular_sampled hn h t hf hf hG hG
    have he := weak_angular_energy_identity hn h ht G
    dsimp only at he ⊢
    rw [← hI,he,weakChargeAngular_eq_defect hn h hG,weakChargeHeatEnergy_eq,
      (roundPrimitiveGraphMap_spec hn ht.le F).1]
    change _ - t * (lpMean (round n) F)^2 = _ - t * μ^2
    rw [hM]

end YauGap.Geometry
