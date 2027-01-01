module

public import Gap.Moving.ActualMovingScore
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Absolute mass, weighted gradient, and total-variation budgets for the
particular Bellman obstacle used in the moving scale. -/
theorem actual_obstacle_mass_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K) :
    let W := obstacleWeight b (weightedH2Value p u)
    let LW := obstacleStressExpression b p h u
    (∀ᵐ x ∂weighted ρ, W x ≤ M^4) ∧
    (∫ x, W x ∂weighted ρ) ≤ M^2*K ∧
    (∫ x, obstacleRelativeEnergy b p A u x ∂weighted ρ) ≤ 144*M^2*K ∧
    (∫ x, |LW x| ∂weighted ρ) ≤ (8*Real.exp 2/ε)*M^2*K := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let Z := fun x => max (V u x-b) 0
  let W := obstacleWeight b (V u)
  let LW := obstacleStressExpression b p h u
  let E := fun x => ⟪A x (roundH2Gradient u x), roundH2Gradient u x⟫_ℝ
  let η := Real.exp 2/ε
  let G := V (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |V q| 0)
  have hη : 0 ≤ η := div_nonneg (Real.exp_nonneg _) hε.le
  have hGP : 0 ≤ᵐ[τ] G := (Lp.coeFn_nonneg _).mpr
    (intrinsicAuxiliaryGraph_nonneg hn p h (pow_pos hε 2) (abs_nonneg (V q)) 0)
  have huq := obstacle_solution_below hn p h hs.le hε.le hu
  have huM : ∀ᵐ x ∂τ, V u x ≤ M := by
    filter_upwards [huq,hq] with x huqx hqx
    exact huqx.trans ((le_abs_self _).trans hqx)
  have hzq : ∀ᵐ x ∂τ, Z x ≤ |V q x| := by
    filter_upwards [huq] with x hux
    exact max_le ((sub_le_self _ hb).trans (hux.trans (le_abs_self _))) (abs_nonneg _)
  have hzM : ∀ᵐ x ∂τ, Z x ≤ M := by
    filter_upwards [hzq,hq] with x hz hqx
    exact hz.trans hqx
  have hzP (x : Amb n) : 0 ≤ Z x := le_max_right _ _
  have hWi := obstacleWeight_integrable p h u b M huM
  have hLW := obstacleStressExpression_integrable p h u b M huM
  have hLi := obstacleStressExpression_integral_zero hn p h u b M huM
  have hEi := roundGraph_stressEnergy_integrable p h u
  have hEp : 0 ≤ᵐ[τ] E := by
    filter_upwards [h.2.2.1.2.2.2.1] with x hx
    exact hx.2.2.1 (roundH2Gradient u x)
  have hGq := L2.integrable_inner (𝕜 := ℝ) G |V q|
  have hGqi : Integrable (fun x => G x*|V q x|) τ := by
    apply hGq.congr
    filter_upwards [Lp.coeFn_abs (V q)] with x hx
    rw [Real.inner_apply,hx]
  have hEw := obstacleRelativeEnergy_integrable p h u b M huM
  have hqq := L2.integrable_inner (𝕜 := ℝ) (V q) (V q)
  have hqqi : Integrable (fun x => |V q x|^2) τ := by
    apply hqq.congr
    exact ae_of_all _ fun x => by dsimp only; rw [Real.inner_apply,sq_abs,pow_two]
  have hqint : (∫ x, |V q x|^2 ∂τ) = ‖V q‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Real.inner_apply,sq_abs,pow_two])
  have hGnorm := intrinsicAuxiliaryGraph_contracts hn p h (pow_pos hε 2) (V q) (l := 0)
    (by simpa only [mul_zero,sub_zero] using sq_nonneg ε)
  have hGint : (∫ x, G x*|V q x| ∂τ) ≤ K := by
    have he : (∫ x, G x*|V q x| ∂τ) = ⟪G,|V q|⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs (V q)] with x hx
      rw [Real.inner_apply,hx]
    rw [he]
    exact ((real_inner_le_norm _ _).trans (by
      rw [norm_abs_eq_norm]
      exact (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg (V q))).trans_eq (by ring))).trans hqK
  have hLupper := heat_obstacle_active_L_le hn p h (s := s) hε hb le_rfl
    (by positivity : 0 ≤ ε^2/32) u q hu
  have hCore : ∀ᵐ x ∂τ, max (LW x) 0 ≤ (4*η*M^2)*(G x*|V q x|) := by
    filter_upwards [hLupper,hGP,hEp,hzM,hzq] with x hLx hGx hEx hMx hZx
    have hGPq := mul_nonneg hGx (abs_nonneg (V q x))
    apply max_le _ (mul_nonneg (by positivity) hGPq)
    change 4*(Z x)^3*L u x-12*(Z x)^2*E x ≤ _
    by_cases hz : 0 < Z x
    · have huB : b < V u x := by have hm := lt_max_iff.mp hz; linarith only [hm.resolve_right (lt_irrefl _) ]
      have hLx' : L u x ≤ η*G x := hLx huB
      have hprod := mul_le_mul_of_nonneg_left hLx' (show 0 ≤ (4 : ℝ)*Z x^3 by positivity)
      have hp := mul_le_mul (pow_le_pow_left₀ (hzP x) hMx 2) hZx (hzP x) (sq_nonneg M)
      have hP : (Z x)^3 ≤ M^2*|V q x| := by
        rwa [show Z x^3 = Z x^2*Z x by ring]
      have h := mul_le_mul_of_nonneg_right hP (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hη) hGx)
      have hErr := mul_nonneg (show 0 ≤ (12 : ℝ)*Z x^2 by positivity) hEx
      nlinarith only [hprod,h,hErr]
    · have heq : Z x = 0 := le_antisymm (le_of_not_gt hz) (hzP x)
      simpa only [heq,zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero] using
        (mul_nonneg (show 0 ≤ (4 : ℝ)*η*M^2 by positivity) hGPq)
  have hLi₁ : Integrable (fun x => max (LW x) 0) τ := hLW.sup (integrable_const 0)
  have hLi₂ := integral_mono_ae hLi₁ (hGqi.const_mul (4*η*M^2)) hCore
  rw [integral_const_mul] at hLi₂
  have hAbs : (∫ x, |LW x| ∂τ) = 2*(∫ x, max (LW x) 0 ∂τ) := by
    have he : (fun x => |LW x|) = fun x => 2*max (LW x) 0 - LW x := by
      funext x
      by_cases hs : 0 ≤ LW x
      · rw [abs_of_nonneg hs,max_eq_left hs]
        ring
      · rw [abs_of_nonpos (le_of_not_ge hs),max_eq_right (le_of_not_ge hs)]
        ring
    rw [he,integral_sub (hLi₁.const_mul 2) hLW,integral_const_mul,hLi,sub_zero]
  refine ⟨hzM.mono (fun x hx => pow_le_pow_left₀ (hzP x) hx 4),?_,?_,?_⟩
  · have hh := integral_mono_ae hWi (hqqi.const_mul (M^2)) (by
      filter_upwards [hzM,hzq] with x hMx hZx
      change Z x^4 ≤ M^2*|V q x|^2
      rw [show Z x^4 = Z x^2*Z x^2 by ring]
      exact mul_le_mul (pow_le_pow_left₀ (hzP x) hMx 2) (pow_le_pow_left₀ (hzP x) hZx 2)
        (sq_nonneg _) (sq_nonneg _))
    rw [integral_const_mul,hqint] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hqK (sq_nonneg M))
  · have hh := integral_mono_ae hEw (hEi.const_mul (16*M^2)) (by
      filter_upwards [hzM,hEp] with x hx he
      rw [obstacleRelativeEnergy,obstacleWeightedGrad_score]
      change 16*(Z x)^2*E x ≤ 16*M^2*E x
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hzP x) hx 2) (by norm_num)) he)
    rw [integral_const_mul] at hh
    have hm := mul_le_mul_of_nonneg_left hE (show 0 ≤ (16 : ℝ)*M^2 by positivity)
    exact hh.trans (hm.trans_eq (by ring))
  · rw [hAbs]
    have hbound := hLi₂.trans (mul_le_mul_of_nonneg_left hGint (show 0 ≤ 4*η*M^2 by positivity))
    have heq : (8*Real.exp 2/ε)*M^2*K = 2*((4*η*M^2)*K) := by dsimp [η]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end YauGap.Moving
