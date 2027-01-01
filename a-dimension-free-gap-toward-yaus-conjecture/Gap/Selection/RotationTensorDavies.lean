module

public import Gap.Selection.RotationTensorHeatJet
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
theorem tensorHeat_weighted_davies (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) {Λ l : ℝ} (hΛ : 0 ≤ Λ) (hl : 0 ≤ l)
    (hφG : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS φ x‖ ≤ Λ) :
    let W := tensorRotationHeat hn (Real.toNNReal l) V
    (∫ x,‖Real.exp (φ x) • Geometry.tensorCoordinates (W x)‖^2 ∂round n) +
      l*(∫ x,‖Real.exp (φ x) • rotationTensorJet W x‖^2 ∂round n) ≤
        Real.exp (4*Λ^2*l)*(∫ x,‖Real.exp (φ x) • Geometry.tensorCoordinates (V x)‖^2 ∂round n) := by
  let a := fun x => Real.exp (φ x)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let W r := tensorRotationHeat hn (Real.toNNReal r) V
  let D r := tensorHeatD (W r)
  let U r x := a x • J (W r x)
  let P r x := a x • J (D r x)
  let U₁ r x := a x • rotationTensorJet (W r) x
  let P₁ r x := a x • rotationTensorJet (D r) x
  let C₀ r x := a x • rotationTensorWeightJet φ (W r x) x
  let C₁ r x := a x • rotationTensorWeightJet φ (D r x) x
  have ha : Continuous a := Real.continuous_exp.comp hφ.continuous
  have ha' := ha.comp (continuous_snd : Continuous (Prod.snd : ℝ × Amb n → Amb n))
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := tensorRotationHeat_contDiff hn _ hV
  have hD (r : ℝ) : ContDiff ℝ ∞ (D r) := (tensorCasimirField_contDiff (hW r)).neg
  have hWc : Continuous (Function.uncurry W) := tensorRotationHeat_joint_continuous hn hV.continuous
  have hDc : Continuous (Function.uncurry D) := (tensorCasimirField_heat_joint_continuous hn hV).neg
  have hWj := YauGap.Geometry.tensorRotationHeat_fderiv_joint_continuous hn hV
  let G r := tensorCasimirField (W r)
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    tensorCasimirHeat_fderiv_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := ha'.smul (J.continuous.comp hWc)
  have hPc : Continuous (Function.uncurry P) := ha'.smul (J.continuous.comp hDc)
  have hU₁c : Continuous (Function.uncurry U₁) :=
    ha'.smul (rotationTensorJet_joint_continuous hWc hWj)
  have hP₁c : Continuous (Function.uncurry P₁) := by
    have he : Function.uncurry P₁ = fun p : ℝ × Amb n => -(a p.2 • rotationTensorJet (G p.1) p.2) := by
      funext p
      change a p.2 • rotationTensorJet (fun y => -G p.1 y) p.2 = _
      rw [rotationTensorJet_neg,smul_neg]
    rw [he]
    exact (ha'.smul (rotationTensorJet_joint_continuous hGc hGj)).neg
  have hC₀ (r : ℝ) : Continuous (C₀ r) :=
    ha.smul (rotationTensorWeightJet_continuous (hW r).continuous hφ)
  have hC₁ (r : ℝ) : Continuous (C₁ r) :=
    ha.smul (rotationTensorWeightJet_continuous (hD r).continuous hφ)
  have hUD (r : ℝ) (hr : 0 < r) (x : Amb n) : HasDerivAt (fun s => U s x) (-P r x) r := by
    have h := J.hasFDerivAt.comp_hasDerivAt r (tensor_heat_casimir_derivative hn hV hr x)
    change HasDerivAt (fun s => a x • J (W s x))
      (-(a x • J (-(tensorCasimirField (W r) x)))) r
    rw [map_neg,smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hJD (r : ℝ) (hr : 0 < r) (x : Amb n) :
      HasDerivAt (fun s => U₁ s x) (-P₁ r x) r := by
    have hg (r : ℝ) : Differentiable ℝ (G r) := (tensorCasimirField_contDiff (hW r)).differentiable (by simp)
    let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
    have hFlip : Continuous flip := continuous_swap
    have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
      Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
    have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
      Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
    have hFd := hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
      hg hG hGd (fun r hr => tensor_heat_casimir_primitive hn hV hr) hr x
    have h := rotationTensorJet_time_derivative (tensor_heat_casimir_derivative hn hV hr x) hFd
    change HasDerivAt (fun s => a x • rotationTensorJet (W s) x)
      (-(a x • rotationTensorJet (fun y => -G r y) x)) r
    rw [rotationTensorJet_neg,smul_neg,neg_neg]
    exact h.const_smul (a x)
  have hBound (F : Amb n → End n) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖a x • rotationTensorWeightJet φ (F x) x‖ ≤ Λ*‖a x • J (F x)‖ := by
    simp only [norm_smul,rotationTensorWeightJet_norm hn φ (F x) hx]
    change ‖a x‖ * (‖gradS φ x‖*‖Geometry.tensorCoordinates (F x)‖) ≤
      Λ*(‖a x‖*‖Geometry.tensorCoordinates (F x)‖)
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hφG x hx) (norm_nonneg (Geometry.tensorCoordinates (F x)))) (norm_nonneg (a x))
    exact h.trans_eq (by ring)
  have hGreen₀ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x,‖U₁ r x‖^2 ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) := by
    have hEq : (∫ x,⟪P r x,U r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₀ r x⟫_ℝ ∂round n) :=
      round_rotationTensorJet_weighted_green hn (hW r) (hW r) hφ
    simpa only [real_inner_comm (P r _) (U r _),real_inner_self_eq_norm_sq] using hEq
  have hGreen₁ (r : ℝ) (_ : 0 < r) : (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n) =
      (∫ x,‖P r x‖^2 ∂round n)-2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) := by
    have he : (∫ x,⟪P r x,P r x⟫_ℝ ∂round n) =
        (∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n)+2*(∫ x,⟪U₁ r x,C₁ r x⟫_ℝ ∂round n) :=
      round_rotationTensorJet_weighted_green hn (hW r) (hD r) hφ
    simpa only [real_inner_self_eq_norm_sq] using eq_sub_of_add_eq he.symm
  have h := round_weighted_heat_jet_bound (U := U) (P := P) (V₁ := U₁) (Q := P₁)
    (B₀ := C₀) (B₁ := C₁) hUc hPc hU₁c hP₁c hC₀ hC₁
    (fun r hr x _ => hUD r hr x) (fun r hr x _ => hJD r hr x) hΛ hl
    (fun r x hx => hBound (W r) x hx) (fun r x hx => hBound (D r) x hx) hGreen₀ hGreen₁
  change (∫ x,‖U l x‖^2 ∂round n)+l*(∫ x,‖U₁ l x‖^2 ∂round n) ≤
    Real.exp (4*Λ^2*l)*(∫ x,‖a x • J (V x)‖^2 ∂round n)
  simpa only [U,W,Real.toNNReal_zero,tensorRotationHeat_zero] using h

end YauGap.Selection
