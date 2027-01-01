module

public import Gap.Geometry.TensorLieGreen
public import Gap.Geometry.TensorLieEnergyBound
public import Gap.Angular.KillingBivectorIdentity

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

abbrev RotationPlanes (n : ℕ) := Fin (n+2) × Fin (n+2)

abbrev TensorLieJet (n : ℕ) := PiLp 2 (fun _ : RotationPlanes n => TensorCoordinates n)

def coordinateKilling (p : RotationPlanes n) : End n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  planeKilling (e p.1) (e p.2)

def rotationTensorJet (V : Amb n → End n) (x : Amb n) : TensorLieJet n :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    Real.sqrt (1/(2*(n : ℝ))) • Geometry.tensorCoordinates (tensorLieDerivative (coordinateKilling p) V x))

def rotationTensorWeightJet (φ : Amb n → ℝ) (T : End n) (x : Amb n) : TensorLieJet n :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    (Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • Geometry.tensorCoordinates T)

theorem rotationTensorJet_normSq (V : Amb n → End n) (x : Amb n) :
    ‖rotationTensorJet V x‖^2 = tensorLieEnergy V x := by
  rw [PiLp.norm_sq_eq_of_L2]
  unfold tensorLieEnergy
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖Real.sqrt (1/(2*(n : ℝ))) • Geometry.tensorCoordinates
    (tensorLieDerivative (coordinateKilling (i,j)) V x)‖^2 =
    (1/(2*(n : ℝ)))*hsSq (tensorLieDerivative (coordinateKilling (i,j)) V x)
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),hsSq]

theorem coordinateKilling_scalar_energy (hn : 0 < n) (φ : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (1/(2*(n : ℝ)))*∑ p : RotationPlanes n, (fderiv ℝ φ x (coordinateKilling p x))^2 =
      ‖gradS φ x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hCoeff (i j) : fderiv ℝ φ x (coordinateKilling (i,j) x) =
      ⟪gradS φ x,planeKilling (e i) (e j) x⟫_ℝ :=
    (Heat.inner_gradS_planeKilling φ x (e i) (e j)).symm.trans (real_inner_comm _ _)
  rw [Fintype.sum_prod_type]
  simp_rw [hCoeff]
  rw [sum_planeKilling_inner_sq,show ⟪gradS φ x,x⟫_ℝ = 0 from proj_tangent hn hx _,
    zero_pow (by decide : 2 ≠ 0),sub_zero,hx,Real.sq_sqrt (by positivity)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem rotationTensorWeightJet_norm (hn : 0 < n) (φ : Amb n → ℝ) (T : End n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖rotationTensorWeightJet φ T x‖ = ‖gradS φ x‖*‖Geometry.tensorCoordinates T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ p : RotationPlanes n,
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • Geometry.tensorCoordinates T‖^2)
      = (‖gradS φ x‖*‖Geometry.tensorCoordinates T‖)^2
  have h (p : RotationPlanes n) :
      ‖(Real.sqrt (1/(2*(n : ℝ))) * fderiv ℝ φ x (coordinateKilling p x)) • Geometry.tensorCoordinates T‖^2 =
      (1/(2*(n : ℝ)))*(fderiv ℝ φ x (coordinateKilling p x))^2*‖Geometry.tensorCoordinates T‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [h]
  rw [← Finset.sum_mul,← Finset.mul_sum,coordinateKilling_scalar_energy hn φ hx,mul_pow]

theorem rotationTensorJet_continuous {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (rotationTensorJet V) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => TensorCoordinates n)).symm.continuous.comp
  apply continuous_pi
  intro p
  exact (Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp
    (tensorLieDerivative_contDiff (coordinateKilling p) hV).continuous).const_smul
    (Real.sqrt (1/(2*(n : ℝ))))

theorem rotationTensorWeightJet_continuous {V : Amb n → End n} (hV : Continuous V)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x => rotationTensorWeightJet φ (V x) x) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => TensorCoordinates n)).symm.continuous.comp
  apply continuous_pi
  intro p
  have h := (hφ.continuous_fderiv (by simp)).clm_apply (coordinateKilling p).continuous
  exact (h.const_mul _).smul (Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hV)

end YauGap.Selection
