module

public import Gap.Selection.RankThreeHeatJet
public import Gap.Selection.HeatPrimitiveMixedDerivative
public import Gap.Selection.LocalizedHeatWeightedJets

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankThreeHeat_weighted_davies (hn : 0 < n) {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {Λ l : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 ≤ l)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    let W := rankThreeRotationHeat hn (Real.toNNReal l) V
    (∫ x,‖Real.exp (φ x) • W x‖^2 ∂round n) +
      l*(∫ x,‖Real.exp (φ x) • rankThreeJet W x‖^2 ∂round n) ≤
        Real.exp (4*Λ^2*l)*(∫ x,‖Real.exp (φ x) • V x‖^2 ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let W r := rankThreeRotationHeat hn (Real.toNNReal r) V
  let D r := rankThreeHeatD (W r)
  let U r x := a x • W r x
  let P r x := a x • D r x
  let U₁ r x := a x • rankThreeJet (W r) x
  let P₁ r x := a x • rankThreeJet (D r) x
  let C₀ r x := a x • rankThreeWeightJet φ (W r x) x
  let C₁ r x := a x • rankThreeWeightJet φ (D r x) x
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have ha' := ha.comp (continuous_snd : Continuous (Prod.snd : ℝ × Amb n → Amb n))
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := rankThreeRotationHeat_contDiff hn _ hV
  have hD (r : ℝ) : ContDiff ℝ ∞ (D r) := (rankThreeCasimir_contDiff (hW r)).neg
  have hWc : Continuous (Function.uncurry W) := rankThreeRotationHeat_joint_continuous hn hV
  have hDc : Continuous (Function.uncurry D) := (rankThreeCasimir_heat_joint_continuous hn hV).neg
  have hWj := rankThreeRotationHeat_fderiv_joint_continuous hn hV
  let G r := rankThreeCasimir (W r)
  have hGc : Continuous (Function.uncurry G) := rankThreeCasimir_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    rankThreeCasimirHeat_fderiv_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := ha'.smul hWc
  have hPc : Continuous (Function.uncurry P) := ha'.smul hDc
  have hU₁c : Continuous (Function.uncurry U₁) :=
    ha'.smul (rankThreeJet_joint_continuous hWc hWj)
  have hP₁c : Continuous (Function.uncurry P₁) := by
    have he : Function.uncurry P₁ = fun p : ℝ × Amb n => -(a p.2 • rankThreeJet (G p.1) p.2) := by
      funext p
      change a p.2 • rankThreeJet (fun y => -G p.1 y) p.2 = _
      rw [rankThreeJet_neg,smul_neg]
    rw [he]
    exact (ha'.smul (rankThreeJet_joint_continuous hGc hGj)).neg
  have hC₀ (r : ℝ) : Continuous (C₀ r) :=
    ha.smul (rankThreeWeightJet_continuous (hW r).continuous hφ)
  have hC₁ (r : ℝ) : Continuous (C₁ r) :=
    ha.smul (rankThreeWeightJet_continuous (hD r).continuous hφ)
  have hUD (r : ℝ) (hr : 0 < r) (x : Amb n) : HasDerivAt (fun s => U s x) (-P r x) r := by
    change HasDerivAt (fun s => a x • W s x)
      (-(a x • (-(rankThreeCasimir (W r) x)))) r
    rw [smul_neg,neg_neg]
    exact (rankThreeHeat_derivative hn hV x hr).const_smul (a x)
  have hJD (r : ℝ) (hr : 0 < r) (x : Amb n) :
      HasDerivAt (fun s => U₁ s x) (-P₁ r x) r := by
    have hFd := rankThreeHeat_fderiv_time_derivative hn hV hr x
    have h := rankThreeJet_time_derivative (rankThreeHeat_derivative hn hV x hr) hFd
    change HasDerivAt (fun s => a x • rankThreeJet (W s) x)
      (-(a x • rankThreeJet (fun y => -G r y) x)) r
    rw [rankThreeJet_neg,smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hBound (F : Amb n → RankThree n) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖a x • rankThreeWeightJet φ (F x) x‖ ≤ Λ*‖a x • F x‖ := by
    simp only [norm_smul,rankThreeWeightJet_norm hn φ (F x) hx]
    change ‖a x‖ * (‖gradS φ x‖*‖F x‖) ≤
      Λ*(‖a x‖*‖F x‖)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφG x hx) (norm_nonneg (F x))) (norm_nonneg (a x))
    exact h.trans_eq (by ring)
  have hGreen₀ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x,‖U₁ r x‖^2 ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) := by
    have hEq : (∫ x,⟪P r x,U r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) :=
      round_rankThreeJet_weighted_green hn (hW r) (hW r) hφ
    simpa only [real_inner_comm (P r _) (U r _),real_inner_self_eq_norm_sq] using hEq
  have hGreen₁ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n) =
      (∫ x,‖P r x‖^2 ∂round n)-2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) := by
    have he : (∫ x,⟪P r x,P r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) :=
      round_rankThreeJet_weighted_green hn (hW r) (hD r) hφ
    simpa only [real_inner_self_eq_norm_sq] using eq_sub_of_add_eq he.symm
  have h := round_weighted_heat_jet_bound (U := U) (P := P) (V₁ := U₁) (Q := P₁)
    (B₀ := C₀) (B₁ := C₁) hUc hPc hU₁c hP₁c hC₀ hC₁
    (fun r hr x _ => hUD r hr x) (fun r hr x _ => hJD r hr x) hΛ hl
    (fun r x hx => hBound (W r) x hx) (fun r x hx => hBound (D r) x hx) hGreen₀ hGreen₁
  change (∫ x,‖U l x‖^2 ∂round n)+l*(∫ x,‖U₁ l x‖^2 ∂round n) ≤
    Real.exp (4*Λ^2*l)*(∫ x,‖a x • V x‖^2 ∂round n)
  simpa only [U,W,Real.toNNReal_zero,rankThreeRotationHeat_zero] using h

end YauGap.Selection
