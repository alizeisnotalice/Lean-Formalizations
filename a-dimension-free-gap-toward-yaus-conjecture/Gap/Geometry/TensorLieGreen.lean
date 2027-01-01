module

public import Gap.Geometry.TensorLieEnergyBound
public import Gap.Angular.KillingStationarity
public import Gap.Geometry.RoughHeatJointJets

/-! # Green's identity for the genuine rotation generator on two-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_lie_scalar_integral_zero (hn : 0 < n) (a b : Amb n)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, fderiv ℝ f x (planeKilling a b x) ∂round n) = 0 := by
  let K := planeKilling a b
  let c : ℝ := (n : ℝ)/((n : ℝ)+1)
  let T := fun x => f x • K x
  have hT : ContDiff ℝ ∞ T := hf.smul K.contDiff
  have hTan (x : Amb n) (_ : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪T x,x⟫_ℝ = 0 := by
    change ⟪f x • K x,x⟫_ℝ = 0
    rw [real_inner_smul_left,planeKilling_tangent,mul_zero]
  have H := isotropic_round_stress hn
  have h0 := H.2.2.2.2 T hT hTan
  have he : (fun x => stressDivTest isotropicStress T x) =ᵐ[round n]
      fun x => c * fderiv ℝ f x (K x) := by
    filter_upwards [round_support n,H.2.2.2.1] with x hx hA
    rw [stressDivTest_smulKilling (hf.differentiable (by simp) x) hA.2.1]
    have hP : proj x (K x) = K x := by
      rw [proj_apply,real_inner_comm (K x) x,planeKilling_tangent,zero_smul,smul_zero,sub_zero]
    change fderiv ℝ f x (c • proj x (K x)) = c * fderiv ℝ f x (K x)
    rw [hP,map_smul,smul_eq_mul]
  rw [integral_congr_ae he,integral_const_mul] at h0
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact div_ne_zero (by exact_mod_cast hn.ne') (by positivity)
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- Leibniz along a true ambient coordinate Killing field. -/
theorem tensorLieDerivative_scalar_mul (K : End n) {f : Amb n → ℝ} {V : Amb n → End n}
    (hf : ContDiff ℝ ∞ f) (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    tensorLieDerivative K (fun y => f y • V y) x =
      fderiv ℝ f x (K x) • V x + f x • tensorLieDerivative K V x := by
  have hd : fderiv ℝ (fun y => f y • V y) x =
      f x • fderiv ℝ V x + (fderiv ℝ f x).smulRight (V x) :=
    fderiv_smul (hf.differentiable (by simp) x) (hV.differentiable (by simp) x)
  unfold tensorLieDerivative
  rw [hd]
  ext1 u
  change (f x • fderiv ℝ V x (K x) u + fderiv ℝ f x (K x) • V x u) +
      f x • V x (K u) - K (f x • V x u) =
    fderiv ℝ f x (K x) • V x u +
      f x • (fderiv ℝ V x (K x) u + V x (K u) - K (V x u))
  rw [map_smul,smul_sub,smul_add]
  abel

theorem tensorCoordinates_rotate_inner (g : TensorRotationGroup n)
    (V W : Amb n → End n) (x : Amb n) :
    ⟪tensorCoordinates (rotateTensor g V x),tensorCoordinates (rotateTensor g W x)⟫_ℝ =
      ⟪tensorCoordinates (V ((g : End n) x)),tensorCoordinates (W ((g : End n) x))⟫_ℝ := by
  have hAdd : rotateTensor g (fun y => V y+W y) x = rotateTensor g V x+rotateTensor g W x := by
    ext1 u
    simp only [rotateTensor_apply]
    change (star g : End n) (V ((g : End n) x) ((g : End n) u) + W ((g : End n) x) ((g : End n) u)) = _
    rw [map_add]
    rfl
  have hh := hsSq_rotateTensor g (fun y => V y+W y) x
  rw [hAdd] at hh
  unfold hsSq at hh
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real] at hh
  have hV := hsSq_rotateTensor g V x
  have hW := hsSq_rotateTensor g W x
  unfold hsSq at hV hW
  linarith only [hh,hV,hW]

/-- The exact negative adjoint of a coordinate Lie differentiation in
round-area Hilbert--Schmidt pairing. -/
theorem round_tensor_lie_green (hn : 0 < n) (a b : Amb n)
    {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x, ⟪tensorCoordinates (tensorLieDerivative (planeKilling a b) V x),tensorCoordinates (W x)⟫_ℝ ∂round n) =
      -(∫ x, ⟪tensorCoordinates (V x),tensorCoordinates (tensorLieDerivative (planeKilling a b) W x)⟫_ℝ ∂round n) := by
  let K := planeKilling a b
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let f := fun x => ⟪J (V x),J (W x)⟫_ℝ
  have hf : ContDiff ℝ ∞ f := (J.contDiff.comp hV).inner ℝ (J.contDiff.comp hW)
  have he (x : Amb n) :
      fderiv ℝ f x (K x) =
        ⟪J (tensorLieDerivative K V x),J (W x)⟫_ℝ + ⟪J (V x),J (tensorLieDerivative K W x)⟫_ℝ := by
    let g := fun s => coordinateRotation a b s
    let e := fun s => (g s : End n)
    have hT := coordinateRotation_curve_derivative_zero a b x
    have hT0 : e 0 x = x := by
      change (coordinateRotation a b 0 : End n) x = x
      rw [coordinateRotation_zero]
      rfl
    have h₁ := ((hf.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0 hT
    rw [hT0] at h₁
    have h₂ := J.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_tensor_derivative_zero a b x hV)
    have h₃ := J.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_tensor_derivative_zero a b x hW)
    have hD := h₂.inner ℝ h₃
    have heF : (fun s => ⟪J (rotateTensor (g s) V x),J (rotateTensor (g s) W x)⟫_ℝ) =
        fun s => f (e s x) := funext fun s => tensorCoordinates_rotate_inner (g s) V W x
    have hZ (Y : Amb n → End n) : rotateTensor (g 0) Y x = Y x := by
      change rotateTensor (coordinateRotation a b 0) Y x = _
      rw [coordinateRotation_zero]
      simp [rotateTensor]
    change HasDerivAt (fun s => ⟪J (rotateTensor (g s) V x),J (rotateTensor (g s) W x)⟫_ℝ)
      (⟪J (rotateTensor (g 0) V x),J (tensorLieDerivative K W x)⟫_ℝ +
        ⟪J (tensorLieDerivative K V x),J (rotateTensor (g 0) W x)⟫_ℝ) 0 at hD
    rw [heF,hZ,hZ] at hD
    have h := h₁.unique hD
    rw [h]
    exact add_comm _ _
  have hF := round_lie_scalar_integral_zero hn a b hf
  have hI₁ : Integrable (fun x => ⟪J (tensorLieDerivative K V x),J (W x)⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((J.continuous.comp (tensorLieDerivative_contDiff K hV).continuous).inner
      (J.continuous.comp hW.continuous))
  have hI₂ : Integrable (fun x => ⟪J (V x),J (tensorLieDerivative K W x)⟫_ℝ) (round n) :=
    round_integrable_of_continuous ((J.continuous.comp hV.continuous).inner
      (J.continuous.comp (tensorLieDerivative_contDiff K hW).continuous))
  change (∫ x, fderiv ℝ f x (K x) ∂round n) = 0 at hF
  simp_rw [he] at hF
  rw [integral_add hI₁ hI₂] at hF
  exact eq_neg_of_add_eq_zero_left hF

/-- The spherical Casimir Dirichlet form with the ordered ambient-plane
normalization used by the actual rotation heat law. -/
theorem round_tensor_casimir_green (hn : 0 < n)
    {V W : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let K := fun i j => planeKilling (e i) (e j)
    (∫ x, ⟪tensorCoordinates (tensorCasimirField V x),tensorCoordinates (W x)⟫_ℝ ∂round n) =
      -(1/(2*(n : ℝ))) * ∑ i, ∑ j, ∫ x,
        ⟪tensorCoordinates (tensorLieDerivative (K i j) V x),
          tensorCoordinates (tensorLieDerivative (K i j) W x)⟫_ℝ ∂round n := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let A := fun i j => tensorLieDerivative (K i j) V
  let B := fun i j => tensorLieDerivative (K i j) W
  let C := fun i j => tensorLieDerivative (K i j) (A i j)
  let F := fun i j x => ⟪J (C i j x),J (W x)⟫_ℝ
  have hC (i j) : ContDiff ℝ ∞ (C i j) :=
    tensorLieDerivative_contDiff _ (tensorLieDerivative_contDiff _ hV)
  have hI (i j) : Integrable (F i j) (round n) := by
    exact round_integrable_of_continuous
      ((J.continuous.comp (hC i j).continuous).inner (J.continuous.comp hW.continuous))
  have hG (i j) : (∫ x, F i j x ∂round n) =
    -(∫ x, ⟪J (A i j x),J (B i j x)⟫_ℝ ∂round n) :=
    round_tensor_lie_green hn (e i) (e j) (tensorLieDerivative_contDiff (K i j) hV) hW
  change (∫ x, ⟪J ((1/(2*(n : ℝ))) • ∑ i, ∑ j, C i j x),J (W x)⟫_ℝ ∂round n) = _
  simp only [map_smul,map_sum,real_inner_smul_left,sum_inner]
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hI _ j),hG,Finset.sum_neg_distrib,mul_neg,neg_mul]
  rfl

theorem round_tensor_casimir_energy (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    -(∫ x, ⟪tensorCoordinates (tensorCasimirField V x),tensorCoordinates (V x)⟫_ℝ ∂round n) =
      ∫ x, tensorLieEnergy V x ∂round n := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let F := fun i j x => hsSq (tensorLieDerivative (K i j) V x)
  have hF (i j) : Continuous (F i j) :=
    (J.continuous.comp (tensorLieDerivative_contDiff _ hV).continuous).norm.pow 2
  have hI (i j) : Integrable (F i j) (round n) := round_integrable_of_continuous (hF i j)
  rw [round_tensor_casimir_green hn hV hV]
  simp only [real_inner_self_eq_norm_sq,neg_mul,neg_neg]
  change _ = ∫ x, (1/(2*(n : ℝ)))*∑ i, ∑ j, F i j x ∂round n
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hI _ j)]
  rfl

end YauGap.Geometry
