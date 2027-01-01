module
public import Gap.Geometry.CommonHighBandPair
public import Gap.Geometry.CommonBandHeatUniform
public import Gap.Moving.HighReceivingSimple

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric YauGap.Endpoint YauGap.Moving YauGap.Heat YauGap.Selection
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_high_receiving_density_gradient (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let R := K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)
    let B := 24*C₀*Real.exp 1935000*(s/t)*max 1 ((t/(l/2))^(3/4 : ℝ))
    measureHeat μ l x ≤ R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ B*R := by
  let v := Q.scale
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let R := K*(s/t)*t^N*(if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1)
  let B := 24*C₀*Real.exp 1935000*(s/t)*max 1 ((t/(l/2))^(3/4 : ℝ))
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s → measureHeat μ l x ≤ R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ B*R
  intro hμσ hHigh
  let : IsFiniteMeasure σ₀ := ⟨by exact (Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμσ
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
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
    have hh := actual_common_high_band_heat_source_mass Q hs
      hc hcc ht hl htU hsmall hlCut hCut N hN hLog hν hνHigh
    change (∫ y, measureHeat ν l y ∂σ) ≤ R*(ν univ).toReal at hh
    rwa [hDirac l hl,hνMass,mul_one] at hh
  have hBx (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : measureHeat μ (l/2) y ≤ B :=
    (measureHeat_mono hn hσ hμσ (half_pos hl) hy).trans
      (common_band_heat_uniform Q hs hc hcc ht (half_pos hl) htU hsmall hy)
  have hRμ := (measureHeat_mono hn hσ hμσ hl hx).trans hRx
  have hB₀ : 0 ≤ B := by
    have hC := hc.trans_le hcc
    dsimp only [B]
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  exact ⟨hRμ,(measureHeat_gradient_variance hn hμ hl hx hBx).trans
    (mul_le_mul_of_nonneg_left hRμ hB₀)⟩

private theorem high_heat_shape_pair {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    let P := if l ≤ t then (t/l)^(3/4 : ℝ)*(l/t)^2 else 1
    let B := max 1 ((t/(l/2))^(3/4 : ℝ))
    P ≤ 1 ∧ B*P ≤ 2 := by
  let P := if l ≤ t then (t/l)^(3/4 : ℝ)*(l/t)^2 else 1
  let B := max 1 ((t/(l/2))^(3/4 : ℝ))
  let a := t/l
  have ha : 0 < a := div_pos ht hl
  have hI : l/t = a⁻¹ := by unfold a; field_simp
  have h₂ : t/(l/2) = 2*a := by unfold a; ring
  have hE : a^(3/4:ℝ)*(l/t)^2 = a^(-(5/4:ℝ)) := by
    rw [hI,inv_pow,show a^(2:ℕ) = a^(2:ℝ) from (Real.rpow_natCast a 2).symm,
      ← Real.rpow_neg ha.le,← Real.rpow_add ha,show (3/4:ℝ)+(-2)= -(5/4) by norm_num]
  have h₂E : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    calc
      (2:ℝ)^(3/4:ℝ) ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  change P ≤ 1 ∧ B*P ≤ 2
  by_cases h : l ≤ t
  · have ha₁ : 1 ≤ a := (one_le_div hl).mpr h
    have hB : B = (2*a)^(3/4:ℝ) := by
      unfold B
      rw [h₂,max_eq_right]
      exact Real.one_le_rpow (by linarith only [ha₁]) (by norm_num)
    have hP : P = a^(-(5/4:ℝ)) := (ite_eq_left h).trans hE
    have hp : P ≤ 1 := by rw [hP]; exact Real.rpow_le_one_of_one_le_of_nonpos ha₁ (by norm_num)
    refine ⟨hp,?_⟩
    rw [hB,hP,Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha.le,mul_assoc,← Real.rpow_add ha]
    have hA : a^((3/4:ℝ)+(-(5/4:ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha₁ (by norm_num)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _) hA).trans h₂E
  · have ha₁ : a ≤ 1 := (div_le_one hl).mpr (le_of_not_ge h)
    unfold P B
    rw [ite_eq_right h,h₂,mul_one]
    exact ⟨le_rfl,max_le (by norm_num)
      ((Real.rpow_le_rpow (by positivity) (by linarith only [ha₁]) (by norm_num : (0:ℝ)≤ 3/4)).trans h₂E)⟩

set_option maxHeartbeats 900000 in
theorem common_high_receiving_simple (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ Q.U) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ Q.U) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := Q.scale
    let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    measureHeat μ l x ≤ K*(s/t)*t^N ∧
      ‖gradS (measureHeat μ l) x‖ ≤ Real.sqrt B*(s/t)*Real.sqrt (t^N)/Real.sqrt l := by
  let v := Q.scale
  let σ := (Q.law).restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let E := 24*C₀*Real.exp 1935000
  let B := 2*E*K
  let D := K*(s/t)*t^N
  let R := if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1
  let S := max 1 ((t/(l/2))^(3/4:ℝ))
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    measureHeat μ l x ≤ D ∧
      ‖gradS (measureHeat μ l) x‖ ≤ Real.sqrt B*(s/t)*Real.sqrt (t^N)/Real.sqrt l
  intro hμ hh
  have hp := common_high_receiving_density_gradient Q hs
    hc hcc ht hl htU hsmall hlCut hCut N hN hLog hx hμ hh
  change measureHeat μ l x ≤ D*R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ E*(s/t)*S*(D*R) at hp
  have hShape : R ≤ 1 ∧ S*R ≤ 2 := high_heat_shape_pair ht hl
  have hC₀ := hc.trans_le hcc
  have hK : 0 ≤ K := by unfold K bandHeatConstant; positivity
  have hQ : 0 ≤ E := by unfold E; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨hp.1.trans (mul_le_of_le_one_right hD hShape.1),?_⟩
  have hF : E*(s/t)*S*(D*R) = E*K*(s/t)^2*t^N*(S*R) := by unfold D; ring
  have hSq := hp.2.trans ((hF.trans_le (mul_le_mul_of_nonneg_left hShape.2 (by positivity))).trans_eq
    (show E*K*(s/t)^2*t^N*2 = B*(s/t)^2*t^N by unfold B; ring))
  have hB : 0 ≤ B := by unfold B; positivity
  apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hB,Real.sq_sqrt (pow_nonneg ht.le _)]
  exact (mul_comm _ l).le.trans hSq

end YauGap.Geometry
