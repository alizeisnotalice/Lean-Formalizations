module

public import Gap.Geometry.TensorHeatSemigroup
public import Gap.Angular.RotationFlowMoments

/-! # The infinitesimal pullback action of a genuine coordinate rotation -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable local instance : NormedAlgebra ℚ (End n) := .restrictScalars ℚ ℝ (End n)

/-- The derivative of orthogonal pullback along a Killing field. The
commutator acts on both slots of the tensor represented as an endomorphism. -/
def tensorLieDerivative (K : End n) (V : Amb n → End n) (x : Amb n) : End n :=
  fderiv ℝ V x (K x) + V x * K - K * V x

theorem coordinateRotation_tensor_derivative_zero (u v x : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    HasDerivAt (fun t => rotateTensor (coordinateRotation u v t) V x)
      (tensorLieDerivative (planeKilling u v) V x) 0 := by
  let K := planeKilling u v
  let g := fun t => coordinateRotation u v t
  let e := fun t => (g t : End n)
  let ev := ContinuousLinearMap.apply ℝ (Amb n) x
  have hE : HasDerivAt e K (0 : ℝ) := by
    change HasDerivAt (fun t : ℝ => exp (t • K)) K 0
    simpa only [zero_smul, exp_zero, one_mul, mul_one] using
      (hasDerivAt_exp_smul_const K (0 : ℝ))
  have hE0 : e 0 = 1 := congrArg (fun U : TensorRotationGroup n => (U : End n))
    (coordinateRotation_zero u v)
  have hS : HasDerivAt (fun t => (star (g t) : End n)) (-K) (0 : ℝ) := by
    let S := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
    have h := S.hasFDerivAt.comp_hasDerivAt 0 hE
    have hK : S K = -K := Rotation.star_planarGenerator u v
    rw [hK] at h
    exact h
  have hS0 : (star (g 0) : End n) = 1 := by
    change star (e 0) = 1
    rw [hE0, star_one]
  have hMove : HasDerivAt (fun t => e t x) (K x) (0 : ℝ) := ev.hasFDerivAt.comp_hasDerivAt 0 hE
  have hMove0 : e 0 x = x := by rw [hE0]; rfl
  have hVV := ((hV.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0 hMove
  have hD := (hS.mul hVV).mul hE
  change HasDerivAt (fun t => rotateTensor (g t) V x)
    (((-K) * V (e 0 x) + (star (g 0) : End n) * fderiv ℝ V (e 0 x) (K x)) * e 0 +
      ((star (g 0) : End n) * V (e 0 x)) * K) 0 at hD
  rw [hMove0, hS0, hE0] at hD
  apply hD.congr_deriv
  simp only [tensorLieDerivative, K, one_mul, mul_one, neg_mul]
  abel

theorem tensorLieDerivative_stabilizer {K : End n} (V : Amb n → End n)
    {x : Amb n} (hx : K x = 0) :
    tensorLieDerivative K (tensorLieDerivative K V) x =
      (V x * K - K * V x) * K - K * (V x * K - K * V x) := by
  simp only [tensorLieDerivative, hx, map_zero, zero_add]

/-- The covariant derivative of the endomorphism slots on the physical
sphere, extending tangent slots by orthogonal projection. -/
def covDTensor (V : Amb n → End n) (x u : Amb n) : End n :=
  (proj x).comp ((fderiv ℝ V x (proj x u)).comp (proj x))

theorem planeKilling_horizontal (hn : 0 < n) {x u : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hu : ⟪u,x⟫_ℝ = 0) :
    let K := (n : ℝ)⁻¹ • planeKilling x u
    K x = u ∧ (proj x).comp (K.comp (proj x)) = 0 := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu' : ⟪x,u⟫_ℝ = 0 := (real_inner_comm u x).trans hu
  refine ⟨?_,?_⟩
  · change (n : ℝ)⁻¹ • planeKilling x u x = u
    rw [planeKilling_apply, real_inner_self_eq_norm_sq, hx, Real.sq_sqrt (by positivity),
      hu, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ h0, one_smul]
  · apply ContinuousLinearMap.ext
    intro z
    change proj x ((n : ℝ)⁻¹ • planeKilling x u (proj x z)) = 0
    rw [planeKilling_apply, real_inner_comm (proj x z) x, proj_tangent hn hx z,
      zero_smul, zero_sub, map_smul, map_neg, map_smul, proj_position_zero hn hx,
      smul_zero, neg_zero, smul_zero]

/-- In the horizontal direction, compressing the derivative of actual
rotation pullback to tangent slots gives the genuine covariant derivative. -/
theorem tensorLieDerivative_horizontal_projected (hn : 0 < n) {x u : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hu : ⟪u,x⟫_ℝ = 0)
    (V : Amb n → End n) (hVrad : V x x = 0)
    (hVtan : ∀ y, ⟪V x y,x⟫_ℝ = 0) :
    let K := (n : ℝ)⁻¹ • planeKilling x u
    (proj x).comp ((tensorLieDerivative K V x).comp (proj x)) = covDTensor V x u := by
  let K := (n : ℝ)⁻¹ • planeKilling x u
  obtain ⟨hK,hP⟩ := planeKilling_horizontal hn hx hu
  let P := proj x
  have hPhoto : P u = u := by
    change proj x u = u
    rw [proj_apply, real_inner_comm u x, hu, zero_smul, smul_zero, sub_zero]
  have hright : (V x).comp P = V x := comp_proj_of_annihilates hVrad
  have hleft (y : Amb n) : P (V x y) = V x y := by
    change proj x (V x y) = V x y
    rw [proj_apply, real_inner_comm (V x y) x, hVtan, zero_smul, smul_zero, sub_zero]
  apply ContinuousLinearMap.ext
  intro y
  change P (fderiv ℝ V x (K x) (P y) + V x (K (P y)) - K (V x (P y))) =
    P (fderiv ℝ V x (P u) (P y))
  rw [hK, hPhoto, map_sub, map_add]
  have hZero (z : Amb n) : P (K (P z)) = 0 := DFunLike.congr_fun hP z
  have h1 : V x (K (P y)) = 0 := by
    calc
      _ = V x (P (K (P y))) := (DFunLike.congr_fun hright (K (P y))).symm
      _ = _ := by rw [hZero, map_zero]
  have h2 : P (K (V x (P y))) = 0 := by
    rw [← hleft (P y)]
    exact hZero (V x (P y))
  rw [h1, h2, map_zero, add_zero, sub_zero]

theorem planeKilling_smul_first (c : ℝ) (x u : Amb n) :
    planeKilling (c • x) u = c • planeKilling x u := by
  apply ContinuousLinearMap.ext
  intro y
  change planeKilling (c • x) u y = c • planeKilling x u y
  simp only [planeKilling_apply, real_inner_smul_left, mul_smul, smul_sub]
  rw [smul_comm (⟪u,y⟫_ℝ) c x]

theorem coordinateRotation_curve_derivative_zero (u v x : Amb n) :
    HasDerivAt (fun t => (coordinateRotation u v t : End n) x) (planeKilling u v x) 0 := by
  let K := planeKilling u v
  let E := ContinuousLinearMap.apply ℝ (Amb n) x
  have h := (hasDerivAt_exp_smul_const K (0 : ℝ))
  have he : HasDerivAt (fun t => (coordinateRotation u v t : End n)) K 0 := by
    change HasDerivAt (fun t : ℝ => exp (t • K)) K 0
    simpa only [zero_smul, exp_zero, one_mul, mul_one] using h
  exact E.hasFDerivAt.comp_hasDerivAt 0 he

/-- Intrinsic ambient derivatives are independent of the ambient extension
when they are tested along a tangential direction. -/
theorem fderiv_eqOn_round_tangent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 0 < n) {f g : Amb n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → f x = g x)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hu : ⟪u,x⟫_ℝ = 0) :
    fderiv ℝ f x u = fderiv ℝ g x u := by
  let a := (n : ℝ)⁻¹ • x
  let γ := fun t => (coordinateRotation a u t : End n) x
  have hG0 : γ 0 = x := by
    unfold γ
    rw [coordinateRotation_zero]
    rfl
  have hK : planeKilling a u x = u := by
    rw [show a = (n : ℝ)⁻¹ • x from rfl, planeKilling_smul_first]
    exact (planeKilling_horizontal hn hx hu).1
  have hγ : HasDerivAt γ u 0 := hK ▸ coordinateRotation_curve_derivative_zero a u x
  have hfd := ((hf.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
  have hgd := ((hg.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hγ
  have hEq : f ∘ γ = g ∘ γ := by
    funext t
    apply he
    exact (Unitary.norm_map (coordinateRotation a u t) x).trans hx
  rw [hG0,hEq] at hfd
  rw [hG0] at hgd
  exact hfd.unique hgd

theorem gradS_eqOn_round (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → f x = g x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    gradS f x = gradS g x := by
  apply ext_inner_right ℝ
  intro u
  unfold gradS
  rw [proj_inner_swap, proj_inner_swap]
  have hF := (hf.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  have hG := (hg.differentiable (by simp) x).hasGradientAt.hasFDerivAt
  change (toDual ℝ (Amb n) (gradient f x)) (proj x u) =
    (toDual ℝ (Amb n) (gradient g x)) (proj x u)
  rw [← hF.fderiv, ← hG.fderiv]
  exact fderiv_eqOn_round_tangent hn hf hg he hx (proj_tangent hn hx u)

end YauGap.Geometry
