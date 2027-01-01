module

public import Gap.Angular.ActualRatioCore
public import Gap.Angular.DyadicObstacleMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual weak ratio (W/q) has the localized multiplier bound
(W15) on every admissible dyadic band. Constants depend only on the clipping
and obstacle parameters. -/
theorem actual_dyadic_ratio_multiplier {ε b M : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∀ (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (s : ℝ) (hs : 0 < s)
      (u q : RoundDomain n)
      (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
      (hXq : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s q y| ≤ M)
      (hq₀ : weightedH2Value p q ≠ 0)
      (hu : ∀ᵐ y ∂weighted ρ, max
        (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
        (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0),
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    ∃ dξ : Amb n → Amb n, VolumeHOne (fun x ↦ W x / weightedH2Value p q x) dξ ∧
      (∀ᵐ x ∂round n,
        obstacleWeightedGrad b p u x-(W x/weightedH2Value p q x) • roundH2Gradient q x =
          weightedH2Value p q x • dξ x) ∧
      (∀ᵐ x ∂weighted ρ, |W x/weightedH2Value p q x| ≤ b⁻¹*W x) ∧
        ∀ {t : ℝ}, 0 < t → 2*t ≤ ε^2/32 → (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1 →
        ∀ {j : ℤ}, (2 : ℝ)^j ≤ (t^24)⁻¹ →
        ∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η →
        (∀ x, x ∉ dyadicBand s v j t → η x = 0) →
        (∫ x,(η x)^2*‖dξ x‖^2 ∂round n) ≤
          (C₀+C₁*(2:ℝ)^j)*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,hRatio⟩ := actual_ratio_multiplier_before_trace hε hε₁ hb hM
  let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C₀,C₁*C,hC₀,mul_nonneg hC₁ hC,?_⟩
  intro n hn ρ A p h s hs u q hq hXq hq₀ hu
  obtain ⟨dξ,hξ,hDiff,hBound,hEnergy⟩ := hRatio n hn ρ A p h s hs u q hq hXq hq₀ hu
  refine ⟨dξ,hξ,hDiff,hBound,?_⟩
  intro t ht htU htSmall j hj η hη hSupport
  let μ := round n
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let F := ∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂μ
  let E := ∫ x,W x*η x^2 ∂τ
  have hTrace := actual_dyadic_band_trace hn p h hs hε hb.le hM u q hq hq₀ hu ht htU htSmall hj hη
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  change (∫ x in dyadicBand s v j t,η x^2 ∂σ) ≤ C*(2:ℝ)^j*s*F at hTrace
  have hWhole : (∫ x in dyadicBand s v j t,η x^2 ∂σ) = E := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hSupport x hx]; norm_num)]
    exact obstacleMeasure_integral τ b (Lp.aestronglyMeasurable _).aemeasurable _
  rw [hWhole] at hTrace
  have hGrad : (∫ x,‖gradS η x‖^2 ∂μ) ≤ F := by
    apply integral_mono ((isotropic_round_stress hn).integrable ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact (isotropic_round_stress hn).integrable
        (((hη.continuous.pow 2).const_mul _).add ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact fun x ↦ le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
  refine (hEnergy hη).trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (div_nonneg hC₁ hs.le))
    (mul_le_mul_of_nonneg_left hGrad hC₀)).trans_eq ?_)
  change C₁/s*(C*(2:ℝ)^j*s*F)+C₀*F = (C₀+C₁*C*(2:ℝ)^j)*F
  field_simp [hs.ne']
  ring

end YauGap.Geometry
