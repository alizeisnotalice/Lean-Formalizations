module

public import Gap.Moving.ActualMovingScore
public import Gap.Moving.HeatDirectionalEstimates
public import Gap.Moving.WeakKillingTransport

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem complement_quadratic_le (hn : 0 < n) {y u : Amb n} (hy : ‖y‖ = Real.sqrt n)
    (hA : Admissible y (A y)) : ⟪complement A y u,u⟫_ℝ ≤ ‖u‖^2 := by
  have hv : 0 ≤ ‖u-proj y u‖^2 := sq_nonneg _
  rw [norm_sub_sq_real,real_inner_comm (proj y u) u,inner_proj_norm hn hy] at hv
  change ⟪proj y u - A y u,u⟫_ℝ ≤ _
  rw [inner_sub_left,inner_proj_norm hn hy]
  linarith only [hv,hA.2.2.1 u]

theorem normalHeatScore_integrable_mul (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {F : Amb n → ℝ} (hF : Integrable F (weighted ρ)) :
    Integrable (fun y => normalHeatScore A t x y * F y) (weighted ρ) := by
  have hS : ∀ᵐ y ∂weighted ρ, y ∈ Metric.sphere (0 : Amb n) (Real.sqrt n) := by
    simpa only [Metric.mem_sphere, dist_zero_right] using h.2.2.1.2.1
  simpa only [smul_eq_mul,mul_comm] using
    integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hS
      (normalHeatScore_continuousOn hn ht hx h.2.1.continuous) hF

/-- Dimension-free derivative control of the genuine weak quartic weight
in any Killing direction whose field has norm at most one. -/
theorem weak_quartic_directional_bound (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (a d : Amb n) (hS : ∀ y : Amb n, ‖y‖ = Real.sqrt n → ‖planeKilling a d y‖ ≤ 1) :
    let W := obstacleWeight b (weightedH2Value p u)
    let H := stressHeatApply (weighted ρ) W t x
    |fderiv ℝ (fun z => stressHeatApply (weighted ρ) W t z) x (planeKilling a d x)| ≤
      Real.sqrt H * Real.sqrt (stressHeatApply (weighted ρ) (obstacleRelativeEnergy b p A u) t x) +
        Real.sqrt H * Real.sqrt (∫ y, normalHeatScore A t x y * W y ∂weighted ρ) := by
  let τ := weighted ρ
  let K := kernel n t x
  let S := planeKilling a d
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  let E := obstacleRelativeEnergy b p A u
  let H := fun y => K y * W y
  let ZA := fun y => K y * E y
  let ZB := fun y => normalHeatScore A t x y * W y
  let PA := fun y => K y * ⟪D y,A y (S y)⟫_ℝ
  let PB := fun y => W y * ⟪gradS K y,complement A y (S y)⟫_ℝ
  have hWi := obstacleWeight_integrable p h u b M hu
  have hEi := obstacleRelativeEnergy_integrable p h u b M hu
  have hHi : Integrable H τ := integrable_stressHeatApply hn ht h.2.2.1.2.1 hWi
  have hAi : Integrable ZA τ := integrable_stressHeatApply hn ht h.2.2.1.2.1 hEi
  have hBi : Integrable ZB τ := normalHeatScore_integrable_mul hn h ht hx hWi
  have hH₀ : 0 ≤ᵐ[τ] H := by
    filter_upwards [h.2.2.1.2.1] with y hy
    exact mul_nonneg (kernel_positive hn ht hx hy).le (obstacleWeight_nonneg _ _ _)
  have hA₀ : 0 ≤ᵐ[τ] ZA := by
    filter_upwards [h.2.2.1.2.1,obstacleRelativeEnergy_nonneg p h u b] with y hy hEy
    exact mul_nonneg (kernel_positive hn ht hx hy).le hEy
  have hB₀ : 0 ≤ᵐ[τ] ZB := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hAy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn ht hx hy).le)
      (obstacleWeight_nonneg _ _ _)
  have hPA : ∀ᵐ y ∂τ, PA y^2 ≤ H y * ZA y := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hAy
    have hSym (v w : Amb n) :
        ⟪A y v,(ContinuousLinearMap.id ℝ (Amb n)) w⟫_ℝ =
          ⟪A y w,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ := by
      change ⟪A y v,w⟫_ℝ = ⟪A y w,v⟫_ℝ
      exact (hAy.2.1 v w).trans (real_inner_comm _ _)
    have hPos (v : Amb n) : 0 ≤ ⟪A y v,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ := hAy.2.2.1 v
    have hp := form_cauchy_schwarz (ContinuousLinearMap.id ℝ (Amb n)) (A y) hSym hPos (D y) (S y)
    have hz : ⟪A y (S y),S y⟫_ℝ ≤ 1 :=
      (hAy.2.2.2.1 _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg (S y)) (hS y hy) 2)
    have hp' : ⟪D y,A y (S y)⟫_ℝ^2 ≤ ⟪A y (D y),D y⟫_ℝ := by
      rw [← hAy.2.1]
      exact hp.trans (mul_le_of_le_one_right (hAy.2.2.1 _) hz)
    have hKD : 0 ≤ K y := (kernel_positive hn ht hx hy).le
    have hW : 0 ≤ W y := obstacleWeight_nonneg _ _ _
    by_cases hW0 : W y = 0
    · have he : (max (weightedH2Value p u y-b) 0)^4 = 0 := hW0
      have hz0 : max (weightedH2Value p u y-b) 0 = 0 := by
        by_contra hne
        exact pow_ne_zero 4 hne he
      have hD0 : D y = 0 := by simp [D,obstacleWeightedGrad,hz0]
      simp [PA,H,ZA,hD0,hW0]
    · have hEq : W y * E y = ⟪A y (D y),D y⟫_ℝ := by
        change W y * (⟪A y (D y),D y⟫_ℝ / W y) = _
        rw [mul_div_cancel₀ _ hW0]
      change (K y * ⟪D y,A y (S y)⟫_ℝ)^2 ≤ (K y*W y)*(K y*E y)
      rw [mul_pow, show (K y*W y)*(K y*E y) = K y^2*(W y*E y) by ring, hEq]
      exact mul_le_mul_of_nonneg_left hp' (sq_nonneg _)
  have hPB : ∀ᵐ y ∂τ, PB y^2 ≤ H y * ZB y := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hAy
    let B := complement A y
    let kG := gradS K y
    have hSym (v w : Amb n) :
        ⟪B v,(ContinuousLinearMap.id ℝ (Amb n)) w⟫_ℝ =
          ⟪B w,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ :=
      (complement_symmetric hAy v w).trans (real_inner_comm _ _)
    have hPos (v : Amb n) : 0 ≤ ⟪B v,(ContinuousLinearMap.id ℝ (Amb n)) v⟫_ℝ := complement_pos hn hy hAy v
    have hp := form_cauchy_schwarz (ContinuousLinearMap.id ℝ (Amb n)) B hSym hPos kG (S y)
    have hz : ⟪B (S y), S y⟫_ℝ ≤ 1 :=
      (complement_quadratic_le hn hy hAy).trans
        (by simpa using pow_le_pow_left₀ (norm_nonneg (S y)) (hS y hy) 2)
    have hp' : ⟪kG,B (S y)⟫_ℝ^2 ≤ ⟪B kG,kG⟫_ℝ := by
      rw [← complement_symmetric hAy]
      exact hp.trans (mul_le_of_le_one_right (complement_pos hn hy hAy _) hz)
    have hk := kernel_positive hn ht hx hy
    change (W y * ⟪kG,B (S y)⟫_ℝ)^2 ≤ (K y*W y)*(⟪B kG,kG⟫_ℝ/(K y)*W y)
    have he : (K y*W y)*(⟪B kG,kG⟫_ℝ/(K y)*W y) = W y^2 * ⟪B kG,kG⟫_ℝ := by
      field_simp [show K y ≠ 0 from hk.ne']
    rw [mul_pow,he]
    exact mul_le_mul_of_nonneg_left hp' (sq_nonneg _)
  have ha := integral_abs_le_sqrt_product hHi hAi hH₀ hA₀ hPA
  have hb' := integral_abs_le_sqrt_product hHi hBi hH₀ hB₀ hPB
  change |fderiv ℝ (fun z => stressHeatApply τ W t z) x (S x)| ≤ _
  rw [stressHeatApply_quartic_Killing hn p h ht u b M hu x a d]
  change |(∫ y, PA y ∂τ) - ∫ y, PB y ∂τ| ≤ _
  exact (abs_sub _ _).trans (add_le_add ha hb')

end YauGap.Moving
