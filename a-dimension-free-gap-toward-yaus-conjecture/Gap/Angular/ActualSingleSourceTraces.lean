module

public import Gap.Angular.ActualSingleCentralTrace
public import Gap.Angular.RoundLengthTrace
public import Gap.Angular.RankThreeBandTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The real single-weight scalar and rank-three traces on an enlarged band
give the inputs for the actual distributional curl bound. -/
theorem actual_single_central_source_traces
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t c C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand c C s v t
    let W := obstacleWeight b (weightedH2Value p u)
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    MeasurableSet S ∧
    (∀ {η : Amb n → ℝ}, ContDiff ℝ ∞ η → (∀ x ∉ S, η x = 0) →
      (∫ x,W x*η x^2 ∂weighted ρ) ≤ K*C*s*scalarFirstEnergy t η) ∧
    (∀ Y : SmoothRankThreeFields n, TangentRankThree Y.val →
      (∫ x in S,W x*‖Y.val x‖^2 ∂weighted ρ) ≤ K*C*s*‖rankThreeSobolevJet n t Y‖^2) := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand c C s v t
  let W := obstacleWeight b (weightedH2Value p u)
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let μ := σ.restrict S
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  have hC : 0 ≤ C := hc.le.trans hcC
  have hK : 0 ≤ K := by unfold K; positivity
  have hD : 0 ≤ K*C*s := by positivity
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv.measurable).inter
    (measurableSet_le hv.measurable measurable_const)
  have hTr {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
      (∫ x,η x^2 ∂μ) ≤ K*C*s*scalarFirstEnergy t η :=
    actual_single_central_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall hη
  have hSi := obstacleMeasure_bound hn p h hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [Measure.smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hSi
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ Measure.restrict_le_self
  have hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p h u b)
  have hWm : AEMeasurable W (τ.restrict S) := ((continuous_posPow 4).comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)).aemeasurable.mono_measure
      Measure.restrict_le_self
  have hConv (F : Amb n → ℝ) : (∫ x,F x ∂μ) = ∫ x in S,W x*F x ∂τ := by
    change (∫ x,F x ∂(τ.withDensity fun x ↦ ENNReal.ofReal (W x)).restrict S) = _
    rw [restrict_withDensity hS,
      integral_withDensity_eq_integral_toReal_smul₀ hWm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      change ENNReal.toReal (ENNReal.ofReal (W x)) • F x = W x*F x
      rw [ENNReal.toReal_ofReal (obstacleWeight_nonneg _ _ _),smul_eq_mul]
  refine ⟨hS,?_,?_⟩
  · intro η hη hηS
    have hE := hConv (fun x ↦ η x^2)
    have hFull : (∫ x in S,W x*η x^2 ∂τ) = ∫ x,W x*η x^2 ∂τ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hηS x hx]; simp)
    exact ((hE.trans hFull).symm.le).trans (hTr hη)
  · intro Y hY
    have hLength := round_length_trace_of_scalar μ hμ ht hD (fun hF ↦ hTr hF) (smoothRankThree Y)
      (rankThreeGradientSq_continuous (smoothRankThree Y))
      (fun _ ha _ hx ↦ regularized_rankThree_length_gradSq_le hn ha (smoothRankThree Y) hY hx)
    rw [hConv] at hLength
    exact hLength.trans (mul_le_mul_of_nonneg_left (rankThree_covariant_energy_le_jet hn ht ht₁ Y hY) hD)

end YauGap.Geometry
