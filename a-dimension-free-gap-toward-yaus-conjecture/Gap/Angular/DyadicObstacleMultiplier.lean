module

public import Gap.Angular.ActualObstacleMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem obstacleMeasure_integral (τ : Measure (Amb n)) (b : ℝ)
    {u : Amb n → ℝ} (hu : AEMeasurable u τ) (f : Amb n → ℝ) :
    (∫ x,f x ∂obstacleMeasure τ b u) = ∫ x, obstacleWeight b u x * f x ∂τ := by
  unfold obstacleMeasure
  have hW : AEMeasurable (obstacleWeight b u) τ := by
    unfold obstacleWeight
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul₀ hW.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    change (ENNReal.ofReal (obstacleWeight b u x)).toReal • f x = _
    rw [ENNReal.toReal_ofReal (obstacleWeight_nonneg _ _ _),smul_eq_mul])

/-- The gradient of the actual weak quartic weight is a localized
multiplier on each admissible dyadic band. -/
theorem actual_obstacle_dyadic_multiplier (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hXq : ∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1)
    {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hSupport : ∀ x, x ∉ dyadicBand s
      (movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)) j t → η x = 0) :
    let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    (∫ x, (η x)^2*‖obstacleWeightedGrad b p u x‖^2 ∂round n) ≤
      ((16*M^4/ε)*C*(2:ℝ)^j+4*M^8)*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  let τ := weighted ρ
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let F := ∫ x, (t⁻¹)*η x^2+‖gradS η x‖^2 ∂round n
  let C := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  have hTrace := actual_dyadic_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hj hη
  change (∫ x in dyadicBand s v j t,η x^2 ∂σ) ≤ C*(2:ℝ)^j*s*F at hTrace
  have hWhole : (∫ x in dyadicBand s v j t,η x^2 ∂σ) = ∫ x, W x*η x^2 ∂τ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hSupport x hx]; norm_num)]
    exact obstacleMeasure_integral τ b (Lp.aestronglyMeasurable _).aemeasurable _
  rw [hWhole] at hTrace
  have hGrad : (∫ x,‖gradS η x‖^2 ∂round n) ≤ F := by
    apply integral_mono ((isotropic_round_stress hn).integrable ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact (isotropic_round_stress hn).integrable
        (((hη.continuous.pow 2).const_mul _).add ((contDiff_gradS hη).continuous.norm.pow 2))
    · exact fun x ↦ le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
  have hMul := actual_obstacle_weight_multiplier hn p h hs hε hε₁ hb hM u q hq hXq hu hη
  change (∫ x, (η x)^2*‖obstacleWeightedGrad b p u x‖^2 ∂round n) ≤
    ((16*M^4/ε)*C*(2:ℝ)^j+4*M^8)*F
  refine hMul.trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (by positivity : 0 ≤ 16*M^4/(ε*s)))
    (mul_le_mul_of_nonneg_left hGrad (by positivity : 0 ≤ 4*M^8))).trans_eq ?_)
  field_simp [hs.ne',hε.ne']

end YauGap.Geometry
