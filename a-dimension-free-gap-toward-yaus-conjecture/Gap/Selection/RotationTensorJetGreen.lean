module

public import Gap.Selection.RotationTensorJet

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- The nonnegative physical generator of rotation heat on two slots. -/
def tensorHeatD (V : Amb n → End n) : Amb n → End n := fun x => -tensorCasimirField V x

theorem rotationTensorJet_inner (V W : Amb n → End n) (x : Amb n) :
    ⟪rotationTensorJet V x,rotationTensorJet W x⟫_ℝ =
      (1/(2*(n : ℝ)))*∑ p : RotationPlanes n,
        ⟪Geometry.tensorCoordinates (tensorLieDerivative (coordinateKilling p) V x),
          Geometry.tensorCoordinates (tensorLieDerivative (coordinateKilling p) W x)⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ⟪Real.sqrt (1/(2*(n : ℝ))) • Geometry.tensorCoordinates (tensorLieDerivative (coordinateKilling p) V x),
    Real.sqrt (1/(2*(n : ℝ))) • Geometry.tensorCoordinates (tensorLieDerivative (coordinateKilling p) W x)⟫_ℝ = _
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]

theorem round_rotationTensorJet_green (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x,⟪Geometry.tensorCoordinates (tensorHeatD V x),Geometry.tensorCoordinates (W x)⟫_ℝ ∂round n) =
      ∫ x,⟪rotationTensorJet V x,rotationTensorJet W x⟫_ℝ ∂round n := by
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let F (p : RotationPlanes n) x :=
    ⟪J (tensorLieDerivative (coordinateKilling p) V x),J (tensorLieDerivative (coordinateKilling p) W x)⟫_ℝ
  have hI (p : RotationPlanes n) : Integrable (F p) (round n) :=
    (Smoothing.round_param n).integrable
      ((J.continuous.comp (tensorLieDerivative_contDiff (coordinateKilling p) hV).continuous).inner
        (J.continuous.comp (tensorLieDerivative_contDiff (coordinateKilling p) hW).continuous))
  simp_rw [rotationTensorJet_inner]
  change _ = ∫ x,(1/(2*(n : ℝ)))*∑ p : RotationPlanes n,F p x ∂round n
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun p _ => hI p),Fintype.sum_prod_type]
  unfold tensorHeatD
  simp only [map_neg,inner_neg_left,integral_neg]
  rw [round_tensor_casimir_green hn hV hW,neg_mul,neg_neg]
  rfl

theorem rotationTensorJet_exp_mul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {W : Amb n → End n} (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    rotationTensorJet (fun y => Real.exp (φ y) • W y) x =
        Real.exp (φ x) • (rotationTensorJet W x+rotationTensorWeightJet φ (W x) x) := by
  ext p : 1
  let K := coordinateKilling p
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change c • J (tensorLieDerivative K (fun y => Real.exp (φ y) • W y) x) =
    Real.exp (φ x) • (c • J (tensorLieDerivative K W x)+(c*fderiv ℝ φ x (K x)) • J (W x))
  have hE : ContDiff ℝ ∞ (fun y => Real.exp (φ y)) := Real.contDiff_exp.comp hφ
  have hD : fderiv ℝ (fun y => Real.exp (φ y)) x (K x) =
      Real.exp (φ x)*fderiv ℝ φ x (K x) := by
    rw [fderiv_exp (hφ.differentiable (by simp) x)]
    rfl
  rw [tensorLieDerivative_scalar_mul K hE hW,hD]
  simp only [map_add,map_smul,smul_add,smul_smul]
  rw [add_comm]
  congr 2 <;> ring

theorem rotationTensorWeightJet_two_smul {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (T : End n) (x : Amb n) :
    rotationTensorWeightJet (fun y => 2*φ y) T x = (2:ℝ) • rotationTensorWeightJet φ T x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  change (c*fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x)) • Geometry.tensorCoordinates T =
    (2:ℝ) • ((c*fderiv ℝ φ x (coordinateKilling p x)) • Geometry.tensorCoordinates T)
  have hD : fderiv ℝ (fun y => 2*φ y) x (coordinateKilling p x) =
      2*fderiv ℝ φ x (coordinateKilling p x) := by
    rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
    rfl
  rw [hD,smul_smul]
  congr 1
  ring

end YauGap.Selection
