module

public import Gap.Angular.RankThreeBandJet
public import Gap.Angular.DyadicRankThreeTrace
public import Gap.Angular.DyadicObstacleMultiplier
public import Gap.Geometry.LocalChargeDualM16

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The value part of the actual Sobolev jet controls its localized mass. -/
theorem rankThree_local_mass_le_jet (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (F : SmoothRankThreeFields n) (hF : TangentRankThree F.val) (S : Set (Amb n)) :
    (∫ x in S,‖F.val x‖^2 ∂round n) ≤ t*‖rankThreeSobolevJet n t F‖^2 := by
  have hW : Integrable (fun x ↦ ‖F.val x‖^2) (round n) :=
    (isotropic_round_stress hn).integrable ((smoothRankThree F).continuous.norm.pow 2)
  have hG := (isotropic_round_stress hn).integrable (rankThreeGradientSq_continuous (smoothRankThree F))
  have hJ := rankThree_covariant_energy_le_jet hn ht ht₁ F hF
  have hV : t⁻¹*(∫ x,‖F.val x‖^2 ∂round n) ≤ ‖rankThreeSobolevJet n t F‖^2 := by
    rw [integral_add (hW.const_mul _) hG,integral_const_mul] at hJ
    exact (le_add_of_nonneg_right (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans hJ
  have hR := mul_le_mul_of_nonneg_left hV ht.le
  rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at hR
  exact (setIntegral_le_integral hW (ae_of_all _ (fun _ ↦ sq_nonneg _))).trans hR

/-- Both scalar and tensor traces on the actual dyadic region, expressed
against the actual weighted stress density. -/
theorem actual_dyadic_source_traces (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32)
    (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1) {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let W := obstacleWeight b (weightedH2Value p u)
    let S := dyadicBand s v j t
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    MeasurableSet S ∧
    (∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x ∉ S, η x = 0) →
      (∫ x,W x*η x^2 ∂weighted ρ) ≤ K*(2:ℝ)^j*s*scalarFirstEnergy t η) ∧
    ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      (∫ x in S,W x*‖F.val x‖^2 ∂weighted ρ) ≤ K*(2:ℝ)^j*s*‖rankThreeSobolevJet n t F‖^2 := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := dyadicBand s v j t
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const (hv.div_const s).measurable).inter
    (measurableSet_lt (hv.div_const s).measurable measurable_const)
  refine ⟨hS,?_,?_⟩
  · intro η hη hηS
    have hTrace := actual_dyadic_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hj hη
    change (∫ x in S,η x^2 ∂σ) ≤ K*(2:ℝ)^j*s*scalarFirstEnergy t η at hTrace
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hηS x hx]; simp),
      obstacleMeasure_integral τ b (Lp.aestronglyMeasurable _).aemeasurable] at hTrace
  · intro F hF
    have hTrace := actual_dyadic_rankThree_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hj (smoothRankThree F) hF
    change (∫ x in S,‖F.val x‖^2 ∂σ) ≤ K*(2:ℝ)^j*s*
      (∫ x,t⁻¹*‖F.val x‖^2+rankThreeGradientSq F.val x ∂round n) at hTrace
    have hC : 0 ≤ K*(2:ℝ)^j*s := by unfold K; positivity
    have h := hTrace.trans (mul_le_mul_of_nonneg_left (rankThree_covariant_energy_le_jet hn ht ht₁ F hF) hC)
    change (∫ x,‖F.val x‖^2 ∂(τ.withDensity fun x ↦ ENNReal.ofReal (W x)).restrict S) ≤ _ at h
    rw [restrict_withDensity hS] at h
    have hWm : AEMeasurable W (τ.restrict S) := ((continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)).aemeasurable.mono_measure
      Measure.restrict_le_self
    rw [integral_withDensity_eq_integral_toReal_smul₀ hWm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    refine (le_of_eq ?_).trans h
    apply integral_congr_ae
    refine ae_of_all _ (fun x ↦ ?_)
    change W x*‖F.val x‖^2 = ENNReal.toReal (ENNReal.ofReal (W x)) • ‖F.val x‖^2
    rw [ENNReal.toReal_ofReal (obstacleWeight_nonneg _ _ _),smul_eq_mul]

end YauGap.Geometry
