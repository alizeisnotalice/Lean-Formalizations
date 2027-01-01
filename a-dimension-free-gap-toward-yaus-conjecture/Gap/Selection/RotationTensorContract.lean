module

public import Gap.Selection.RotationTensorDaviesNorm
public import Gap.Selection.RotationTensorPrimitiveTime

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem tensorRotationHeat_jet_time_derivative (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => tensorRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => rotationTensorJet (W l) x) (rotationTensorJet (tensorCasimirField (W r)) x) r := by
  let W l := tensorRotationHeat hn (Real.toNNReal l) V
  let G l := tensorCasimirField (W l)
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    tensorCasimirHeat_fderiv_joint_continuous hn hV
  have hg (l : ℝ) : Differentiable ℝ (G l) :=
    (tensorCasimirField_contDiff (tensorRotationHeat_contDiff hn _ hV)).differentiable (by simp)
  let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
  have hFlip : Continuous flip := continuous_swap
  have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
    Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
  have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
    Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
  have hFd := hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
    hg hG hGd (fun r hr => tensor_heat_casimir_primitive hn hV hr) hr x
  exact rotationTensorJet_time_derivative (tensor_heat_casimir_derivative hn hV hr x) hFd

theorem antitoneOn_heat_energy {E : ℝ → ℝ} (hc : Continuous E)
    (hd : ∀ r > 0, ∃ e ≤ (0:ℝ), HasDerivAt E e r) : AntitoneOn E (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hc.continuousOn
  · intro r hr
    rw [interior_Ici] at hr
    obtain ⟨_,_,h⟩ := hd r hr
    exact h.differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    obtain ⟨e,he,h⟩ := hd r hr
    rw [h.deriv]
    exact he

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem tensorRoundH1_heat_contract (hn : 0 < n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {t l : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) :
    tensorRoundH1 t (tensorRotationHeat hn (Real.toNNReal l) V) ≤ tensorRoundH1 t V := by
  let W l := tensorRotationHeat hn (Real.toNNReal l) V
  let G l := tensorCasimirField (W l)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let U l x := J (W l x)
  let P l x := J (G l x)
  let U₁ l := rotationTensorJet (W l)
  let P₁ l := rotationTensorJet (G l)
  let M l := ∫ x,‖U l x‖^2 ∂round n
  let K l := ∫ x,‖U₁ l x‖^2 ∂round n
  have hWc : Continuous (Function.uncurry W) := tensorRotationHeat_joint_continuous hn hV.continuous
  have hGc : Continuous (Function.uncurry G) := tensorCasimirField_heat_joint_continuous hn hV
  have hUc : Continuous (Function.uncurry U) := J.continuous.comp hWc
  have hPc : Continuous (Function.uncurry P) := J.continuous.comp hGc
  have hU₁c : Continuous (Function.uncurry U₁) := rotationTensorJet_joint_continuous hWc
    (YauGap.Geometry.tensorRotationHeat_fderiv_joint_continuous hn hV)
  have hP₁c : Continuous (Function.uncurry P₁) := rotationTensorJet_joint_continuous hGc
    (tensorCasimirHeat_fderiv_joint_continuous hn hV)
  have hW (r : ℝ) : ContDiff ℝ ∞ (W r) := tensorRotationHeat_contDiff hn _ hV
  have hG (r : ℝ) : ContDiff ℝ ∞ (G r) := tensorCasimirField_contDiff (hW r)
  have hMc : Continuous M := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U p.1 p.2‖^2)
    exact hUc.norm.pow 2
  have hM : AntitoneOn M (Ici 0) := by
    apply antitoneOn_heat_energy hMc
    intro r hr
    have h := round_normSq_derivative hUc hPc hr (fun l hl x _ =>
      J.hasFDerivAt.comp_hasDerivAt l (tensor_heat_casimir_derivative hn hV hl x))
    refine ⟨_,?_,h⟩
    have he := round_rotationTensorJet_green hn (hW r) (hW r)
    change (∫ x,⟪J (-(G r x)),U r x⟫_ℝ ∂round n) = (∫ x,⟪U₁ r x,U₁ r x⟫_ℝ ∂round n) at he
    simp only [map_neg,inner_neg_left,integral_neg,real_inner_self_eq_norm_sq] at he
    change -(∫ x,⟪P r x,U r x⟫_ℝ ∂round n) = K r at he
    have hEq : (∫ x,⟪U r x,P r x⟫_ℝ ∂round n) = -(K r) := by
      rw [← he,neg_neg]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    rw [hEq]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have hKc : Continuous K := by
    apply (Smoothing.round_param n).continuous_integral (f := fun l x => ‖U₁ l x‖^2)
    change Continuous (fun p : ℝ × Amb n => ‖U₁ p.1 p.2‖^2)
    exact hU₁c.norm.pow 2
  have hK : AntitoneOn K (Ici 0) := by
    apply antitoneOn_heat_energy hKc
    intro r hr
    have h := round_normSq_derivative hU₁c hP₁c hr (fun l hl x _ => tensorRotationHeat_jet_time_derivative hn hV hl x)
    refine ⟨_,?_,h⟩
    have he := round_rotationTensorJet_green hn (hW r) (hG r)
    change (∫ x,⟪J (-(G r x)),P r x⟫_ℝ ∂round n) = ∫ x,⟪U₁ r x,P₁ r x⟫_ℝ ∂round n at he
    simp only [map_neg,inner_neg_left,integral_neg] at he
    change -(∫ x,⟪P r x,P r x⟫_ℝ ∂round n) = _ at he
    simp only [real_inner_self_eq_norm_sq] at he
    rw [← he]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (integral_nonneg fun _ => sq_nonneg _))
  have h₀ : W 0 = V := by simp [W]
  have h := add_le_add (hK (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl)
    (mul_le_mul_of_nonneg_left (hM (show (0:ℝ) ∈ Ici 0 from le_rfl) (show l ∈ Ici 0 from hl) hl) (inv_nonneg.mpr ht))
  unfold tensorRoundH1
  apply Real.sqrt_le_sqrt
  change K l+t⁻¹*M l ≤ (∫ x,‖rotationTensorJet V x‖^2 ∂round n) +
    t⁻¹*(∫ x,‖J (V x)‖^2 ∂round n)
  simpa only [K,M,U,U₁,h₀] using h

end YauGap.Selection
