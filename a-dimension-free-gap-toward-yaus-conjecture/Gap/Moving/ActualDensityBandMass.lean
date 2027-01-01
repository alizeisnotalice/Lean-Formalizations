module

public import Gap.Moving.AuxiliaryBandHeat
public import Gap.Moving.ObstacleMassBudget
public import Gap.Moving.ActualMovingJets

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

set_option maxHeartbeats 1050000 in
/-- The whole positive density in the long-time error has a uniform
mass bound on the original moving central band. -/
theorem actual_long_density_band_mass {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (htl : t ≤ l)
    (htU : 2*t ≤ ε^2/32) (hlU : l ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let H := actualMovingDensity hn p pair hε b u q
    (∫ x, H l x ∂σ) ≤ (24*C₀*Real.exp 1935000)*(s/t)*
      (1+auxiliaryCorrectionCoeff ε*U^4)*(M^2*K) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let W := obstacleWeight b (weightedH2Value p u)
  let H := actualMovingDensity hn p pair hε b u q
  let C := auxiliaryCorrectionCoeff ε
  let R := auxiliaryQuartic C l p (intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q| l)
  let J := 24*C₀*Real.exp 1935000*(s/t)
  change (∫ x, H l x ∂σ) ≤ J*(1+C*U^4)*(M^2*K)
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hK : 0 ≤ K := (sq_nonneg _).trans hqK
  have hJ : 0 ≤ J := by have := hc.trans_le hcc; dsimp only [J]; positivity
  have hl := ht.trans_le htl
  have hrp : max 1 ((t/l)^(3/4 : ℝ)) = 1 := max_eq_left
    (Real.rpow_le_one (div_nonneg ht.le hl.le) ((div_le_one hl).mpr htl) (by norm_num))
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hW := obstacleWeight_integrable p pair u b M huM
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (obstacleWeight_nonneg _ _)
  have hR := (auxiliary_quartic_mass hn p pair (pow_pos hε 2) hC hM hl
    (by linarith only [hlU,sq_nonneg ε]) (weightedH2Value p q) hq hqK).1
  have hσdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσdom
  let S := sphere (0:Amb n) (Real.sqrt n)
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have hσS : ∀ᵐ x ∂σ, x ∈ S := hσ.mono fun x hx => by
    simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  have hI (D : Amb n → ℝ) (hD : Integrable D τ) : Integrable (stressHeatApply τ D l) σ := by
    have h := (stressHeatApply_smooth hn pair hl hD).continuous.continuousOn.integrableOn_compact
      (μ := σ) (isCompact_sphere (0:Amb n) (Real.sqrt n))
    change Integrable (stressHeatApply τ D l) (σ.restrict S) at h
    rwa [Measure.restrict_eq_self_of_ae_mem hσS] at h
  have hWeq (x : Amb n) : measureHeat σ₀ l x = stressHeatApply τ W l x :=
    measureHeat_withDensity_real hW.aestronglyMeasurable.aemeasurable hW₀ l x
  have hWall := actual_band_heat_source_mass hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht hl htU
    hsmall (ν := σ₀) (obstacleMeasure_support p pair u b)
  have hMass : (σ₀ univ).toReal = ∫ y, W y ∂τ := by
    change (τ.withDensity (fun y => ENNReal.ofReal (W y)) univ).toReal = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hW hW₀,ENNReal.toReal_ofReal (integral_nonneg_of_ae hW₀)]
  change (∫ x, measureHeat σ₀ l x ∂σ) ≤ J*max 1 ((t/l)^(3/4 : ℝ))*(σ₀ univ).toReal at hWall
  simp_rw [hWeq,hrp,mul_one,hMass] at hWall
  have hWbound := (actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE).2.1
  have hRall := actual_auxiliary_band_heat hn p pair hs hε hb hM u q hq hqK hq₀ hu hc hcc ht hl htU hlU hsmall
  change (∫ x, stressHeatApply τ R l x ∂σ) ≤ J*max 1 ((t/l)^(3/4:ℝ))*(C*l^4*M^2*K) at hRall
  rw [hrp,mul_one] at hRall
  have hRbound : C*l^4*M^2*K ≤ C*U^4*M^2*K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlU 4) hC) (sq_nonneg M)) hK
  have he : H l = fun x => stressHeatApply τ W l x+stressHeatApply τ R l x := by
    funext x
    exact stressHeatApply_add hn hl pair.2.2.1.2.1 hW hR
  rw [he,integral_add (hI _ hW) (hI _ hR)]
  exact (add_le_add (hWall.trans (mul_le_mul_of_nonneg_left hWbound hJ))
    (hRall.trans (mul_le_mul_of_nonneg_left hRbound hJ))).trans_eq (by ring)

end YauGap.Moving
