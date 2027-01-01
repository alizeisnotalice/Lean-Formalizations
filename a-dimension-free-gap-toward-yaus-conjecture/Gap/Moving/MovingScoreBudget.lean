module

public import Gap.Moving.HeatNormalScore

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}
    {x : Amb n} {t : ℝ}

theorem integrable_stressHeatApply (hn : 0 < n) (ht : 0 < t)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : Integrable f τ) :
    Integrable (fun y => kernel n t x y * f y) τ := by
  have hk : Continuous (kernel n t x) :=
    (series_smooth hn 0 0 ht).continuous.comp (coord_smooth x).continuous
  obtain ⟨B, hB⟩ := norm_ae_bounded_round hτ hk.continuousOn
  exact hf.bdd_mul hk.aestronglyMeasurable hB

theorem stressHeatApply_add (hn : 0 < n) (ht : 0 < t)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) {f g : Amb n → ℝ}
    (hf : Integrable f τ) (hg : Integrable g τ) :
    stressHeatApply τ (f+g) t x = stressHeatApply τ f t x + stressHeatApply τ g t x := by
  unfold stressHeatApply
  simpa only [Pi.add_apply, mul_add] using
    integral_add (integrable_stressHeatApply hn ht (x := x) hτ hf)
      (integrable_stressHeatApply hn ht (x := x) hτ hg)

theorem stressHeatApply_smul (f : Amb n → ℝ) (a : ℝ) :
    stressHeatApply τ (a • f) t x = a * stressHeatApply τ f t x := by
  unfold stressHeatApply
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (kernel n t x _), integral_const_mul]

theorem stressHeatApply_mono (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) {f g : Amb n → ℝ}
    (hf : Integrable f τ) (hg : Integrable g τ) (hfg : f ≤ᵐ[τ] g) :
    stressHeatApply τ f t x ≤ stressHeatApply τ g t x := by
  unfold stressHeatApply
  apply integral_mono_ae (integrable_stressHeatApply hn ht hτ hf) (integrable_stressHeatApply hn ht hτ hg)
  filter_upwards [hτ,hfg] with y hy h
  exact mul_le_mul_of_nonneg_left h (kernel_positive hn ht hx hy).le

theorem stressHeatApply_nonneg (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : ∀ᵐ y ∂τ, ‖y‖ = Real.sqrt n) {f : Amb n → ℝ} (hf : 0 ≤ᵐ[τ] f) :
    0 ≤ stressHeatApply τ f t x := by
  apply integral_nonneg_of_ae
  filter_upwards [hτ,hf] with y hy hf'
  exact mul_nonneg (kernel_positive hn ht hx hy).le hf'

/-- The quantitative Hamilton-to-score step of (7.6), with the weak
Green pairings taken against the actual round heat kernel. -/
theorem moving_normal_score_budget (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : IsStress τ A) (hA : Continuous A)
    {W R Lw Lr Ew Er Rt : Amb n → ℝ}
    (hWi : Integrable W τ) (hRi : Integrable R τ) (hLwi : Integrable Lw τ) (hLri : Integrable Lr τ)
    (hEwi : Integrable Ew τ) (hEri : Integrable Er τ) (hRti : Integrable Rt τ)
    (hWp : 0 ≤ᵐ[τ] W) (hRp : 0 ≤ᵐ[τ] R) (hEwp : 0 ≤ᵐ[τ] Ew)
    (hErp : 0 ≤ᵐ[τ] Er)
    (hW : ∀ᵐ y ∂τ, Lw y ≤ W y/(8*t) + R y/t - (3/4)*Ew y)
    (hR : ∀ᵐ y ∂τ, Rt y - Lr y ≥ Rt y/2 + 2*R y/t + (3/4)*Er y)
    (hGreen : (∫ y, Lop A (kernel n t x) y * (W+R) y ∂τ) =
      stressHeatApply τ (Lw+Lr) t x) :
    (∫ y, normalHeatScore A t x y * (W+R) y ∂τ) +
        (1/2) * stressHeatApply τ (Ew+Er+Rt) t x ≤
      deriv (fun r => stressHeatApply τ (W+R) r x) t +
        stressHeatApply τ Rt t x + (5/8) * stressHeatApply τ (W+R) t x / t := by
  let P := fun f : Amb n → ℝ => stressHeatApply τ f t x
  have hFp : 0 ≤ᵐ[τ] (W+R) := by
    filter_upwards [hWp,hRp] with y hw hr
    exact add_nonneg hw hr
  have hscore := integrated_normalHeatScore_le hn ht hx hτ hA (hWi.add hRi) hFp
  rw [hGreen] at hscore
  let Z := (1/(8*t)) • W + (1/2 : ℝ) • Rt + (-(3/4 : ℝ)) • Ew + (-(3/4 : ℝ)) • Er
  have hWi' : Integrable ((1/(8*t)) • W) τ := hWi.const_mul _
  have hRti' : Integrable ((1/2 : ℝ) • Rt) τ := hRti.const_mul _
  have hEwi' : Integrable ((-(3/4 : ℝ)) • Ew) τ := hEwi.const_mul _
  have hEri' : Integrable ((-(3/4 : ℝ)) • Er) τ := hEri.const_mul _
  have hZi : Integrable Z τ := ((hWi'.add hRti').add hEwi').add hEri'
  have hLP : P (Lw+Lr) ≤ P Z := by
    apply stressHeatApply_mono hn ht hx hτ.2.1 (hLwi.add hLri) hZi
    filter_upwards [hW,hR,hRp] with y hw hr hrp
    change Lw y + Lr y ≤ (1/(8*t))*W y + (1/2)*Rt y + (-(3/4))*Ew y + (-(3/4))*Er y
    have hh : 0 ≤ R y/t := div_nonneg hrp ht.le
    rw [one_div, mul_comm ((8*t)⁻¹), ← div_eq_mul_inv]
    rw [mul_div_assoc] at hr
    linarith only [hw,hr,hh]
  have hZP : P Z =
      (1/(8*t)) * P W + (1/2)*P Rt - (3/4)*P Ew - (3/4)*P Er := by
    dsimp only [Z,P]
    rw [stressHeatApply_add hn ht hτ.2.1 ((hWi'.add hRti').add hEwi') hEri',
      stressHeatApply_add hn ht hτ.2.1 (hWi'.add hRti') hEwi',
      stressHeatApply_add hn ht hτ.2.1 hWi' hRti']
    simp only [stressHeatApply_smul]
    ring
  have hEP : P (Ew+Er+Rt) = P Ew + P Er + P Rt := by
    dsimp only [P]
    rw [stressHeatApply_add hn ht hτ.2.1 (hEwi.add hEri) hRti,
      stressHeatApply_add hn ht hτ.2.1 hEwi hEri]
  have hFR : P (W+R) = P W + P R := stressHeatApply_add hn ht hτ.2.1 hWi hRi
  have hE0 : 0 ≤ P Ew := stressHeatApply_nonneg hn ht hx hτ.2.1 hEwp
  have hE1 : 0 ≤ P Er := stressHeatApply_nonneg hn ht hx hτ.2.1 hErp
  have hR0 : 0 ≤ P R := stressHeatApply_nonneg hn ht hx hτ.2.1 hRp
  have hR0' : 0 ≤ P R / t := div_nonneg hR0 ht.le
  rw [hZP] at hLP
  change _ + (1/2)*P (Ew+Er+Rt) ≤ _ + P Rt + (5/8)*P (W+R)/t
  change _ ≤ _ + P (Lw+Lr) + P (W+R)/(2*t) at hscore
  rw [hEP,hFR]
  rw [hFR] at hscore
  have hnum1 : (1/(8*t)) * P W = (P W/t)/8 := by ring
  have hnum2 : (P W+P R)/(2*t) = (P W/t + P R/t)/2 := by ring
  have hnum3 : (5/8)*(P W+P R)/t = (5/8)*(P W/t + P R/t) := by ring
  rw [hnum1] at hLP
  rw [hnum2] at hscore
  rw [hnum3]
  linarith only [hLP,hscore,hE0,hE1,hR0']

end YauGap.Moving
