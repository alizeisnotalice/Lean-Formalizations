module

public import Gap.Moving.HighReceivingGradient

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace YauGap.Moving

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

/-- Uniform dimension-free bounds for the high receiving end. The heat
gradient estimate has only the integrable factor (l^{-1/2}). -/
theorem actual_high_receiving_simple {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {c₀ C₀ t l : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (hl : 0 < l)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hlCut : l ≤ cutoffTime t) (hCut : 2*cutoffTime t ≤ ε^2/32) (N : ℕ)
    (hN : (10^9 : ℝ)*((N:ℝ)+1) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {μ : Measure (Amb n)} :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*K
    measureHeat μ l x ≤ K*(s/t)*t^N ∧
      ‖gradS (measureHeat μ l) x‖ ≤ Real.sqrt B*(s/t)*Real.sqrt (t^N)/Real.sqrt l := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := (obstacleMeasure (weighted ρ) b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let K := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let Q := 24*C₀*Real.exp 1935000
  let B := 2*Q*K
  let D := K*(s/t)*t^N
  let R := if l ≤ t then (t/l)^(3/4:ℝ)*(l/t)^2 else 1
  let S := max 1 ((t/(l/2))^(3/4:ℝ))
  change μ ≤ σ → (t^18)⁻¹ ≤ v t x/s →
    measureHeat μ l x ≤ D ∧
      ‖gradS (measureHeat μ l) x‖ ≤ Real.sqrt B*(s/t)*Real.sqrt (t^N)/Real.sqrt l
  intro hμ hh
  have hp := actual_high_receiving_density_gradient hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc ht hl htU hsmall hlCut hCut N hN hLog hx hμ hh
  change measureHeat μ l x ≤ D*R ∧ l*‖gradS (measureHeat μ l) x‖^2 ≤ Q*(s/t)*S*(D*R) at hp
  have hShape : R ≤ 1 ∧ S*R ≤ 2 := high_heat_shape_pair ht hl
  have hC₀ := hc.trans_le hcc
  have hK : 0 ≤ K := by unfold K bandHeatConstant; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨hp.1.trans (mul_le_of_le_one_right hD hShape.1),?_⟩
  have hF : Q*(s/t)*S*(D*R) = Q*K*(s/t)^2*t^N*(S*R) := by unfold D; ring
  have hSq := hp.2.trans ((hF.trans_le (mul_le_mul_of_nonneg_left hShape.2 (by positivity))).trans_eq
    (show Q*K*(s/t)^2*t^N*2 = B*(s/t)^2*t^N by unfold B; ring))
  have hB : 0 ≤ B := by unfold B; positivity
  apply (le_div_iff₀ (Real.sqrt_pos.2 hl)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hl.le,Real.sq_sqrt hB,Real.sq_sqrt (pow_nonneg ht.le _)]
  exact (mul_comm _ l).le.trans hSq

end YauGap.Moving
