module

public import Gap.Moving.SingleWeightObstacle
public import Gap.Moving.PhysicalW3Time
public import Gap.Moving.CrossingCostIdent
public import Gap.Moving.LogBandLength
public import Gap.Moving.ActualPrimitiveBandInclusion

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal Topology

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

set_option maxHeartbeats 3300000 in
/-- Proposition 7.1 for the original smooth positive stress, with the
graph realizations of (q,Xq,y), literal obstacle heat inputs, and both
angular averages. All constants and permitted times are dimension free. -/
theorem proposition_7_1 {ε b M c C : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hb : 0 < b) (hM : 0 ≤ M) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ T₀ L₃ L₄ : ℝ, 0 < T₀ ∧ 0 < L₃ ∧ 0 < L₄ ∧
      ∀ {n : ℕ} (hn₂ : 2 ≤ n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A) {s K : ℝ} (hs : s ∈ Ioc 0 1)
        (q qX y : RoundDomain n)
        (hqY : weightedH2Value p q = weightedH2X p pair.1.continuous s y)
        (hqX : weightedH2Value p qX = weightedH2X p pair.1.continuous s q)
        (hqBound : ∀ᵐ x ∂weighted ρ, |weightedH2Value p q x|+|weightedH2Value p qX x| ≤ M)
        (hK : singleWeightEnergy p pair s q qX y ≤ K),
      let hn : 0 < n := by omega
      let V := weightedH2Value p
      let L := weightedH2L p A pair.2.1.continuous
      let X := weightedH2X p pair.1.continuous s
      ∃ u : RoundDomain n,
        (∀ᵐ x ∂weighted ρ, max
          (obstacleY p pair ε u x-V (intrinsicHeatAverageGraph hn p pair (ε^2) q) x)
          (obstacleZ p pair s ε u x-obstacleZ p pair s ε q x) = 0) ∧
        (∀ᵐ x ∂weighted ρ, V u x ≤ V q x) ∧
        (‖V (q-u)‖^2+ε*s*‖(q-u).val.2.1‖^2+ε*⟪L u,V u⟫_ℝ+ε^2*⟪L u,X u⟫_ℝ ≤ 9*ε*K) ∧
        (V q ≠ 0 →
          let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
          let σ := obstacleMeasure (weighted ρ) b (V u)
          ∀ T ∈ Ioc 0 T₀,
          (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
            (0 < v t x ∧ -48 ≤ t*deriv (fun l => Real.log (v l x)) t ∧
              t*deriv (fun l => Real.log (v l x)) t ≤ 96 ∧
              ‖gradS (Real.log ∘ v t) x‖ ≤ 68/Real.sqrt t ∧ |lapS (Real.log ∘ v t) x| ≤ 9360/t) ∧
            (v t x ≤ scaleCeiling s t/(2^52:ℝ) →
              (1/4:ℝ) ≤ t*deriv (fun l => Real.log (v l x)) t ∧
              v t x/96 ≤ scalePrimitive v t x ∧ scalePrimitive v t x ≤ 4*v t x)) ∧
          (∀ x, ‖x‖ = Real.sqrt n →
            volume {w : ℝ | Real.exp w ≤ T ∧ x ∈ centralBand c C s v (Real.exp w)} ≤
              ENNReal.ofReal (8*Real.log (C/c)+Real.log ((2^52:ℝ)*C/c)/48)) ∧
          (∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
            scalePrimitive v t x/s ∈ Icc c C → v t x/s ∈ Icc (c/4) (96*C)) ∧
          (∃ W : Amb n → ℝ, Charge W ∧ W =ᵐ[weighted ρ] obstacleWeight b (V u) ∧
            raw (ρ*W) = σ ∧ singleWeightW3 (ρ := ρ) (A := A) hn W σ v s c C T ≤ ENNReal.ofReal (L₃*s*K)) ∧
          ∃ a : ℝ × Amb n → ℝ, Measurable a ∧
            (∀ α x, 0 < a (α,x) →
              α ∈ Icc (1:ℝ) 2 ∧ ‖x‖ = Real.sqrt n ∧ a (α,x) ∈ Ioc 0 T ∧ v (a (α,x)) x = α*s) ∧
            (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
              ∀ t ∈ Ioc 0 T, v t x = α*s → a (α,x) = t) ∧
            (∀ α ∈ Icc (1:ℝ) 2, ∀ x, ‖x‖ = Real.sqrt n →
              ∀ t ∈ Ioc 0 T, v t x = α*s →
                ∃ f : Amb n → ℝ, f x = t ∧ DifferentiableAt ℝ f x ∧
                  (∀ᶠ z in 𝓝 x, v (f z) z = α*s) ∧
                  (∀ᶠ z in 𝓝 x, ‖z‖ = Real.sqrt n → f z ∈ Ioc 0 T → a (α,z) = f z) ∧
                  ‖gradS (Real.sqrt ∘ f) x‖ ≤ 136 ∧
                  centralCrossingCost A v a (α,x) = ENNReal.ofReal
                    ⟪A x (gradS (Real.log ∘ Real.sqrt ∘ f) x),gradS (Real.log ∘ Real.sqrt ∘ f) x⟫_ℝ) ∧
            (∫⁻ α in Icc (1:ℝ) 2,∫⁻ x,centralCrossingCost A v a (α,x) ∂σ) ≤ ENNReal.ofReal (L₄*K)) := by
  obtain ⟨T₁,L₃,L₄,hT₁,hL₃,hL₄,hBounds⟩ := single_weight_actual_bounds hε hε₁.le hb hM hc hcc
  obtain ⟨T₂,hT₂,hTime⟩ := exists_single_weight_short_time hε (by norm_num : (0:ℝ) < 2)
  obtain ⟨T₃,hT₃,hBand⟩ := actual_primitive_band_inclusion hε hc hcc
  refine ⟨min (min T₁ T₂) T₃,L₃,L₄,lt_min (lt_min hT₁ hT₂) hT₃,hL₃,hL₄,?_⟩
  intro n hn₂ ρ A p pair s K hs q qX y hqY hqX hqBound hK hn V L X
  obtain ⟨hK₀,hqK,hy,hKE,u,hu,huq,hW1,hE⟩ := single_weight_obstacle hn p pair hs.1 hε hε₁.le q qX y hqX hK
  refine ⟨u,hu,huq,hW1,?_⟩
  intro hq₀ v σ T hT
  have hq : ∀ᵐ x ∂weighted ρ, |V q x| ≤ M :=
    hqBound.mono fun x hx => (le_add_of_nonneg_right (abs_nonneg (V qX x))).trans hx
  have hQ : ∀ᵐ x ∂weighted ρ, |X q x| ≤ M := by
    rw [← hqX]
    exact hqBound.mono fun x hx => (le_add_of_nonneg_left (abs_nonneg (V q x))).trans hx
  have hT₁₂ : T ≤ min T₁ T₂ := hT.2.trans (min_le_left _ _)
  have hT₀ : T ∈ Ioc 0 T₁ := ⟨hT.1,hT₁₂.trans (min_le_left _ _)⟩
  obtain ⟨hScale,hW3,a,ha,ha₁,ha₂,hW4⟩ :=
    hBounds hn₂ p pair hs.1 hT₀ u q y hq hq₀ hu hqK hE hqY hQ hKE hy
  obtain ⟨hTle,hTU,hTcut,hTsmall,hTrest⟩ := hTime T hT.1 (hT₁₂.trans (min_le_right _ _))
  refine ⟨hScale,?_,?_,hW3,a,ha,ha₁,ha₂,?_,hW4⟩
  · intro x hx
    exact actual_log_band_length hn p pair hs.1 hε hb.le hM u q hq hq₀ hu hc hcc hTU hx
  · intro t ht x hx
    have ht₃ : t ∈ Ioc 0 T₃ := ⟨ht.1,ht.2.trans (hT.2.trans (min_le_right _ _))⟩
    exact hBand hn p pair hs.1 hb.le hM u q hq hq₀ hu ht₃ hx
  · intro α hα x hx t ht htEq
    have hA : v t x ≤ scaleCeiling s t/(2^52:ℝ) := by
      have hP : α*(2^52:ℝ)*t^48 ≤ 1 := by
        have hB : 2*(2^52:ℝ)*T^48 ≤ 1 := by
          refine le_trans ?_ hTsmall
          have hN : (2:ℝ) ≤ (1536*2)*Real.exp 1920000 := by
            have hh := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1920000)
            linarith only [hh]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hN (by norm_num)) (pow_nonneg hT.1.le _)
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hα.2 (by norm_num))
          (pow_le_pow_left₀ ht.1.le ht.2 48) (pow_nonneg ht.1.le _)
          (by norm_num)).trans hB
      rw [htEq]
      change α*s ≤ (s/t^48)/(2^52:ℝ)
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2^52),le_div_iff₀ (pow_pos ht.1 _)]
      have h := mul_le_mul_of_nonneg_right hP hs.1.le
      linarith only [h]
    obtain ⟨f,hf,hLevel,hLoc,hDer,hRadius,hLog⟩ := actual_central_crossing_log_germ hn p pair hs.1
      hε hb.le hM u q hq hq₀ hu ht hTU hx a (fun y hy l hl he => ha₂ α hα y hy l hl he) hA htEq
    exact ⟨f,hf,hDer.differentiableAt,hLevel,hLoc,hRadius,
      centralCrossingCost_eq_log_energy ht.1 (ha₂ α hα x hx t ht htEq) hLog⟩

end YauGap.Moving
