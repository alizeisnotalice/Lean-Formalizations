module

public import Gap.Angular.ActualSingleSourceTraces
public import Gap.Angular.LocalObstacleSourcePair
public import Gap.Geometry.LocalCurrentDual

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual scalar short heat trace in W10 also controls ordinary
lengths of genuine tangent vector fields on the enlarged band. -/
theorem actual_single_central_vector_trace (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t c C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hTan : RankOne.Tangent Y)
    :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand c C s v t
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    let W := obstacleWeight b (weightedH2Value p u)
    (∫ x in S,W x*‖Y x‖^2 ∂weighted ρ) ≤ K*C*s*(RankOne.hOne t Y)^2 := by
  let τ := weighted ρ
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand c C s v t
  let W := obstacleWeight b (weightedH2Value p u)
  let σ := obstacleMeasure τ b (weightedH2Value p u)
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv.measurable).inter
    (measurableSet_le hv.measurable measurable_const)
  have hGrad (a : ℝ) (ha : 0 < a) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖gradS (regularizedLength a Y) x‖^2 ≤ hsSq (covD Y x) := by
    have hMetric (w : Amb n) : ⟪Y x, fderiv ℝ Y x (proj x w)⟫_ℝ = ⟪Y x,covD Y x w⟫_ℝ := by
      change _ = ⟪Y x,proj x (fderiv ℝ Y x (proj x w))⟫_ℝ
      rw [← proj_inner_swap x,proj_eq_self_of_tangent (hTan x hx)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (regularizedLength_gradS_bound ha hY (covD Y x) hMetric) 2).trans
      (round_opNorm_sq_le_hsSq _)
  have hSi := obstacleMeasure_bound hn p h hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hSi
  let μ₀ := σ.restrict S
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le _ Measure.restrict_le_self
  have hμ₀ : ∀ᵐ x ∂μ₀, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p h u b)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC : 0 ≤ C := hc.le.trans hcC
  have hD : 0 ≤ K*C*s := by positivity
  have hTr {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
      (∫ x,η x^2 ∂μ₀) ≤ K*C*s*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂μ) :=
    actual_single_central_band_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall hη
  have hTrace := round_length_trace_of_scalar μ₀ hμ₀ ht hD (fun hF ↦ hTr hF) hY
    (RankOne.cont_hsSq hY) hGrad
  have hLI : Integrable (fun x ↦ ‖Y x‖^2) μ := round_integrable_of_continuous (hY.continuous.norm.pow 2)
  have hDI : Integrable (fun x ↦ hsSq (covD Y x)) μ := round_integrable_of_continuous (RankOne.cont_hsSq hY)
  have hJ₀ : 0 ≤ (∫ x,hsSq (covD Y x) ∂μ)+t⁻¹*(∫ x,‖Y x‖^2 ∂μ) :=
    add_nonneg (integral_nonneg (fun x ↦ sq_nonneg ‖tensorCoordinates (covD Y x)‖))
      (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hH : (∫ x,t⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂μ) = (RankOne.hOne t Y)^2 := by
    rw [integral_add (hLI.const_mul _) hDI,integral_const_mul,RankOne.hOne,
      Real.sq_sqrt hJ₀]
    ring
  change (∫ x in S,‖Y x‖^2 ∂σ) ≤ K*C*s*(∫ x,t⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂μ) at hTrace
  rw [hH] at hTrace
  have hWE : (∫ x in S,‖Y x‖^2 ∂σ) = ∫ x in S,W x*‖Y x‖^2 ∂τ := by
    change (∫ x,‖Y x‖^2 ∂(τ.withDensity fun x ↦ ENNReal.ofReal (W x)).restrict S) = _
    rw [restrict_withDensity hS]
    have hWm : AEMeasurable W (τ.restrict S) := ((continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)).aemeasurable.mono_measure
      Measure.restrict_le_self
    rw [integral_withDensity_eq_integral_toReal_smul₀ hWm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x ↦ by
      change ENNReal.toReal (ENNReal.ofReal (W x)) • ‖Y x‖^2 = W x*‖Y x‖^2
      rw [ENNReal.toReal_ofReal (obstacleWeight_nonneg b (weightedH2Value p u) x),smul_eq_mul])
  rw [hWE] at hTrace
  exact hTrace

/-- The actual weak rank-one source retains its W13 cost after any bounded
measurable cutoff on an enlarged single-obstacle band. -/
theorem actual_single_localized_vector_source_cost (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t c C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hc : 0 < c) (hcC : c ≤ C)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hTan : RankOne.Tangent Y)
    {χ : Amb n → ℝ} (hχ : Measurable χ) (hχB : ∀ x, |χ x| ≤ 1) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let S := centralBand c C s v t
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    let dW := obstacleWeightedGrad b p u
    (∫ x in S,χ x*⟪A x (dW x),Y x⟫_ℝ ∂weighted ρ)^2 ≤
      K*C*s*(∫ x in S,obstacleRelativeEnergy b p A u x ∂weighted ρ)*(RankOne.hOne t Y)^2 := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let S := centralBand c C s v t
  let dW := obstacleWeightedGrad b p u
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  let E := ∫ x in S,obstacleRelativeEnergy b p A u x ∂τ
  have hC : 0 ≤ C := hc.le.trans hcC
  have hD : 0 ≤ K*C*s := by unfold K; positivity
  have hTrace := actual_single_central_vector_trace hn p h hs hε hb hM u q hq hq₀ hu ht htU hc hcC hsmall hY hTan
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hCost := obstacle_vector_source_weighted_local_cost p h u b M huM hY.continuous S
    hχ.aestronglyMeasurable (ae_of_all _ hχB)
  have hBound := hCost.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTrace) (Real.sqrt_nonneg _))
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hBound 2
  have hE₀ : 0 ≤ E := integral_nonneg_of_ae (ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b))
  change |∫ x in S,χ x*⟪A x (dW x),Y x⟫_ℝ ∂τ|^2 ≤ (Real.sqrt E*Real.sqrt (K*C*s*(RankOne.hOne t Y)^2))^2 at hSq
  rw [sq_abs,mul_pow,Real.sq_sqrt hE₀,Real.sq_sqrt (mul_nonneg hD (sq_nonneg _))] at hSq
  exact hSq.trans_eq (by ring)

end YauGap.Geometry
