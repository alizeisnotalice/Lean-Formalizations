module

public import Gap.Recovery.AnnulusScore
public import Gap.Recovery.AnnulusMovement
public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Moving
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

def chargeCurrent (ρ : Amb n → ℝ) (A : Amb n → End n) (u : Amb n → ℝ)
    (x : Amb n) : Amb n := ρ x • A x (gradS u x)

theorem divS_scalar_mul_tangent {f : Amb n → ℝ} {Y : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y) {x : Amb n} (hTan : ⟪Y x,x⟫_ℝ = 0) :
    divS (fun y => f y • Y y) x = f x * divS Y x + ⟪gradS f x,Y x⟫_ℝ := by
  rw [divS, covD_scalar_mul_tangent hf hY hTan, ContinuousLinearMap.toLinearMap_add,
    map_add, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, trace_round_rankOne]
  rfl

theorem round_grad_div_green (hn : 0 < n) {f : Amb n → ℝ} {Y : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, ⟪gradS f x,Y x⟫_ℝ ∂round n) = -(∫ x, f x * divS Y x ∂round n) := by
  have h := integral_divS_eq_zero hn (hf.smul hY) (fun x hx => by
    change ⟪f x • Y x,x⟫_ℝ = 0
    rw [real_inner_smul_left, hTan x hx, mul_zero])
  change (∫ x, divS (fun y => f y • Y y) x ∂round n) = 0 at h
  have h₁ : Integrable (fun x => f x * divS Y x) (round n) :=
    round_integrable_of_continuous (hf.continuous.mul (contDiff_divS hY).continuous)
  have h₂ : Integrable (fun x => ⟪gradS f x, Y x⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS hf).continuous.inner hY.continuous)
  rw [integral_congr_ae ((round_support n).mono fun x hx =>
    divS_scalar_mul_tangent hf hY (hTan x hx)), integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_right h

theorem chargeCurrent_smooth {ρ u : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (chargeCurrent ρ A u) := h.1.smul (h.2.1.clm_apply (contDiff_gradS hu))

theorem chargeCurrent_tangent {ρ u : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ⟪chargeCurrent ρ A u x,x⟫_ℝ = 0 := by
  have hh := (h.2.2.2 x hx).2.1
  rw [chargeCurrent, real_inner_smul_left, hh.2.1, hh.1, inner_zero_right, mul_zero]

theorem source_Lop_eq_heat_divCharge (hn : 0 < n) {ρ u : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hu : ContDiff ℝ ∞ u) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    (∫ y, Lop A (kernel n t x) y * u y ∂weighted ρ) =
      -heatApply (kernel n) t (divS (chargeCurrent ρ A u)) x := by
  let K := kernel n t x
  let R := chargeCurrent ρ A u
  have hK := kernel_slice hn ht x
  have hEnergy := mixedEnergy_eq_integral_Lop hn h hK hu
  have hR := chargeCurrent_smooth h hu
  have hRT (y : Amb n) (hy : ‖y‖ = Real.sqrt n) : ⟪R y,y⟫_ℝ = 0 :=
    chargeCurrent_tangent h hy
  have hGreen := round_grad_div_green hn hK hR hRT
  calc
    _ = mixedEnergy (weighted ρ) A K u := by
      rw [hEnergy]
      simp only [mul_comm]
    _ = ∫ y, ⟪gradS K y, R y⟫_ℝ ∂round n := by
      unfold mixedEnergy
      rw [weighted_integral_eq_mul h]
      apply integral_congr_ae
      apply (round_support n).mono
      intro y hy
      have hA := (h.2.2.2 y hy).2.1
      change ρ y * ⟪A y (gradient K y), gradient u y⟫_ℝ = ⟪gradS K y, R y⟫_ℝ
      rw [show R y = ρ y • A y (gradS u y) from rfl, real_inner_smul_right,
        show A y (gradS u y) = A y (gradient u y) from
          DFunLike.congr_fun (comp_proj_of_annihilates hA.1) _, gradS, proj_inner_swap,
        proj_eq_self_of_tangent (show ⟪A y (gradient u y),y⟫_ℝ = 0 from by
          rw [hA.2.1, hA.1, inner_zero_right]),
        hA.2.1]
    _ = _ := by
      rw [hGreen, heatApply, ite_eq_right ht.ne']

/-- The weighted normal-score time derivative has the actual covariant
divergence source of (M.40), without an independent normal-score input. -/
theorem annulus_weighted_normalScore_le (hn : 0 < n) {ρ e : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (he : ContDiff ℝ ∞ e) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, normalScoreEnergy n A x t y * e y ^ 2 ∂weighted ρ) ≤
      deriv (fun r => stressHeatApply (weighted ρ) (fun y => e y^2) r x) t +
      stressHeatApply (weighted ρ) (fun y => e y^2) t x / (2*t) -
      heatApply (kernel n) t (divS (chargeCurrent ρ A (fun y => e y ^ 2))) x := by
  have hE : ContDiff ℝ ∞ (fun y => e y ^ 2) := he.pow _
  have hI := h.2.2.1.integrable hE.continuous
  have hN := integrated_normalHeatScore_le hn ht hx h.2.2.1 h.2.1.continuous hI
    (Eventually.of_forall fun y => sq_nonneg (e y))
  rw [source_Lop_eq_heat_divCharge hn h hE ht x] at hN
  unfold normalHeatScore at hN
  unfold normalScoreEnergy
  linarith only [hN]

end YauGap.Recovery
