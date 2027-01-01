module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerDensityMoments
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Polynomial
open Polynomial.Chebyshev
open scoped ENNReal

-- R587.cornerAngleMeasure is defined in the literal public mathematical vocabulary.

theorem cornerAngleMeasure_integral {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(f:ℝ→ℝ):
    ∫θ,f θ ∂cornerAngleMeasure σ=∫θ in (0:ℝ)..Real.pi,cornerDensity σ θ*f θ:=by
  unfold cornerAngleMeasure
  rw [integral_withDensity_eq_integral_toReal_smul ((cornerDensity_cont hσ hσ1).measurable.ennreal_ofReal)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)),intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [ENNReal.toReal_ofReal (cornerDensity_nonneg hσ hσ1 _),smul_eq_mul]

theorem cornerAngleMeasure_probability {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1):IsProbabilityMeasure (cornerAngleMeasure σ):=by
  constructor
  unfold cornerAngleMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI:IntervalIntegrable (cornerDensity σ) volume 0 Real.pi:=(cornerDensity_cont hσ hσ1).intervalIntegrable _ _
  rw [←ofReal_integral_eq_lintegral_ofReal hI.1 (ae_of_all _ (cornerDensity_nonneg hσ hσ1)),
    ←intervalIntegral.integral_of_le Real.pi_pos.le,cornerDensity_integral_one hσ hσ1,ENNReal.ofReal_one]

-- R587.cornerScalarPoly is defined in the literal public mathematical vocabulary.

theorem cornerScalarPoly_one (σ:ℝ):
    cornerScalarPoly σ 1=C ((Real.sqrt (1+σ))⁻¹)*U ℝ 1:=by
  simp [cornerScalarPoly,U_neg_one]

theorem cornerScalarPoly_succ_eval (σ x:ℝ)(n:ℕ):
    (cornerScalarPoly σ (n+1)).eval x=
      (Real.sqrt (1+σ))⁻¹*((U ℝ ((n+1:ℕ):ℤ)).eval x-σ*(U ℝ (((n+1:ℕ):ℤ)-2)).eval x):=by
  simp [cornerScalarPoly]

theorem cornerAngleMeasure_U_even {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ):
    ∫θ,(U ℝ ((2*n:ℕ):ℤ)).eval (Real.cos θ) ∂cornerAngleMeasure σ=σ^n:=by
  rw [cornerAngleMeasure_integral hσ hσ1,cornerDensity_U_even hσ hσ1]

theorem cornerAngleMeasure_U_odd {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ):
    ∫θ,(U ℝ ((2*n+1:ℕ):ℤ)).eval (Real.cos θ) ∂cornerAngleMeasure σ=0:=by
  rw [cornerAngleMeasure_integral hσ hσ1,cornerDensity_U_odd hσ hσ1]

theorem cornerAngleMeasure_poly_integrable {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(P:Polynomial ℝ):
    Integrable (fun θ:ℝ=>P.eval (Real.cos θ)) (cornerAngleMeasure σ):=by
  letI:=cornerAngleMeasure_probability hσ hσ1
  obtain ⟨C,hC⟩:∃C:ℝ,∀x∈Icc (-1:ℝ) 1,‖P.eval x‖≤C:=
    isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
  apply Integrable.of_bound ((P.continuous.comp Real.continuous_cos).aestronglyMeasurable) C
  exact ae_of_all _ fun θ=>hC _ ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩

theorem cornerAngleMeasure_P_mean {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ):
    ∫θ,(cornerScalarPoly σ n).eval (Real.cos θ) ∂cornerAngleMeasure σ=if n=0 then 1 else 0:=by
  haveI:=cornerAngleMeasure_probability hσ hσ1
  cases n with
  | zero=>simp [cornerScalarPoly]
  | succ n=>
    rw [if_neg (by omega)]
    simp_rw [cornerScalarPoly_succ_eval]
    rw [integral_const_mul,integral_sub (cornerAngleMeasure_poly_integrable hσ hσ1 _) ((cornerAngleMeasure_poly_integrable hσ hσ1 _).const_mul _),integral_const_mul]
    rcases Nat.even_or_odd (n+1) with h|h
    · obtain ⟨j,hj⟩:=h
      have he:n+1=2*j:=by omega
      have hj0:0<j:=by omega
      have he2:(((n+1:ℕ):ℤ)-2)=((2*(j-1):ℕ):ℤ):=by omega
      rw [he2,he,cornerAngleMeasure_U_even hσ hσ1,cornerAngleMeasure_U_even hσ hσ1,
        ←pow_succ',show j-1+1=j by omega,sub_self,mul_zero]
    · obtain ⟨j,hj⟩:=h
      have he:n+1=2*j+1:=by omega
      rw [he,cornerAngleMeasure_U_odd hσ hσ1]
      by_cases hj0:j=0
      · subst j
        simp [U_neg_one]
      · have he2:(((2*j+1:ℕ):ℤ)-2)=((2*(j-1)+1:ℕ):ℤ):=by omega
        rw [he2,cornerAngleMeasure_U_odd hσ hσ1,mul_zero,sub_zero,mul_zero]

end R587
