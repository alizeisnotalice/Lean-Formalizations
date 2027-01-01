module

public import Gap.Moving.HighSourceMoment
public import Gap.Moving.MeasureHeatVariance

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace YauGap.Moving

open YauGap.Heat

/-- The density and squared gradient of any positive source dominated
by the central restricted weight, evaluated at a high receiving point. -/
theorem actual_high_receiving_density_gradient {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ ε^2/32) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let R := K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)
    let B := 24*C₀*Real.exp 1935000*(s/t)*max 1 ((t/(l/2))^(3/4 : ℝ))
    measureHeat μ l x ≤ R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ B*R := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ₀ := obstacleMeasure (weighted ρ) b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let R := K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)
  let B := 24*C₀*Real.exp 1935000*(s/t)*max 1 ((t/(l/2))^(3/4 : ℝ))
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s → measureHeat μ l x ≤ R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ B*R
  intro hμσ hHigh
  have hσL := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hσL
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμσ
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n := (ae_mono hμσ) hσ
  let ν := Measure.dirac x
  have hν : ∀ᵐ y ∂ν, ‖y‖ = Real.sqrt n :=
    (ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet).2 hx
  have hνHigh : ∀ᵐ y ∂ν, (t^18)⁻¹ ≤ v t y/s := ae_dirac_eq x ▸ hHigh
  have hνMass : (ν univ).toReal = 1 := by simp [ν]
  have hDirac (r : ℝ) (hr : 0 < r) : (∫ y, measureHeat ν r y ∂σ) = measureHeat σ r x := by
    rw [integral_measureHeat_swap hn hσ hν hr]
    simp only [ν,integral_dirac]
  have hRx : measureHeat σ l x ≤ R := by
    have hh := actual_high_band_heat_source_mass hn p pair hs hε hb hM u q hq hq₀ hu
      hc hcc ht hl htU hsmall hlCut hCut N hN hLog hν hνHigh
    change (∫ y, measureHeat ν l y ∂σ) ≤ R*(ν univ).toReal at hh
    rwa [hDirac l hl,hνMass,mul_one] at hh
  have hBx (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : measureHeat μ (l/2) y ≤ B := by
    have hν' : ∀ᵐ z ∂Measure.dirac y, ‖z‖ = Real.sqrt n :=
      (ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet).2 hy
    have hh := actual_band_heat_source_mass hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht (half_pos hl)
      htU hsmall hν'
    change (∫ z, measureHeat (Measure.dirac y) (l/2) z ∂σ) ≤ B*((Measure.dirac y) univ).toReal at hh
    rw [integral_measureHeat_swap hn hσ hν' (half_pos hl),integral_dirac,Measure.dirac_apply_of_mem (mem_univ _),
      ENNReal.toReal_one,mul_one] at hh
    exact (measureHeat_mono hn hσ hμσ (half_pos hl) hy).trans hh
  have hRμ := (measureHeat_mono hn hσ hμσ hl hx).trans hRx
  have hB₀ : 0 ≤ B := by
    have hC := hc.trans_le hcc
    dsimp only [B]
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  exact ⟨hRμ,(measureHeat_gradient_variance hn hμ hl hx hBx).trans
    (mul_le_mul_of_nonneg_left hRμ hB₀)⟩

end YauGap.Moving
