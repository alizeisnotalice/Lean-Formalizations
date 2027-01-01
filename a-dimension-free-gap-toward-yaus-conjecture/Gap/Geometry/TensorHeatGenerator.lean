module

public import Gap.Geometry.TensorHeatBasis
public import Mathlib.Algebra.Module.LinearMap.End

/-! # The ordinary coordinate generator and the local rough Laplacian split -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- The ambient smooth tensor fields form the common domain of the
infinitesimal rotation representation and its iterates. -/
abbrev smoothTensorFields (n : ℕ) : Submodule ℝ (Amb n → End n) where
  carrier := {V | ContDiff ℝ ∞ V}
  add_mem' := by
    intro V W hV hW
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ W at hW
    change ContDiff ℝ ∞ (fun x => V x + W x)
    exact hV.add hW
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Amb n => (0 : End n))
    exact contDiff_const
  smul_mem' := by
    intro c V hV
    change ContDiff ℝ ∞ V at hV
    change ContDiff ℝ ∞ (fun x => c • V x)
    exact hV.const_smul c

theorem mem_smoothTensorFields (V : Amb n → End n) :
    V ∈ smoothTensorFields n ↔ ContDiff ℝ ∞ V := by rfl

def tensorLieAction (K : End n) : Module.End ℝ (smoothTensorFields n) where
  toFun V := ⟨tensorLieDerivative K V, (mem_smoothTensorFields _).2
    (tensorLieDerivative_contDiff K ((mem_smoothTensorFields _).1 V.property))⟩
  map_add' := by
    intro V W
    apply Subtype.ext
    funext x
    have hV : ContDiff ℝ ∞ (V : Amb n → End n) := (mem_smoothTensorFields _).1 V.property
    have hW : ContDiff ℝ ∞ (W : Amb n → End n) := (mem_smoothTensorFields _).1 W.property
    have hD := fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)
    change tensorLieDerivative K (↑V + ↑W) x = tensorLieDerivative K V x + tensorLieDerivative K W x
    simp only [tensorLieDerivative, hD, Pi.add_apply, add_mul, mul_add]
    apply ContinuousLinearMap.ext
    intro y
    change fderiv ℝ (↑V : Amb n → End n) x (K x) y + fderiv ℝ (↑W : Amb n → End n) x (K x) y +
      (V.val x (K y) + W.val x (K y)) - (K (V.val x y) + K (W.val x y)) =
      (fderiv ℝ (↑V : Amb n → End n) x (K x) y + V.val x (K y) - K (V.val x y)) +
      (fderiv ℝ (↑W : Amb n → End n) x (K x) y + W.val x (K y) - K (W.val x y))
    abel
  map_smul' := by
    intro a V
    apply Subtype.ext
    funext x
    exact tensorLieDerivative_smul_field a K V x

theorem tensorLieDerivative_add_generator (K L : End n)
    (V : Amb n → End n) (x : Amb n) :
    tensorLieDerivative (K+L) V x = tensorLieDerivative K V x + tensorLieDerivative L V x := by
  apply ContinuousLinearMap.ext
  intro y
  change fderiv ℝ V x (K x + L x) y + V x (K y + L y) - (K (V x y) + L (V x y)) =
    (fderiv ℝ V x (K x) y + V x (K y) - K (V x y)) +
    (fderiv ℝ V x (L x) y + V x (L y) - L (V x y))
  simp only [map_add]
  change fderiv ℝ V x (K x) y + fderiv ℝ V x (L x) y + (V x (K y) + V x (L y)) -
    (K (V x y) + L (V x y)) = _
  abel

def tensorLieActionLinear : End n →ₗ[ℝ] Module.End ℝ (smoothTensorFields n) where
  toFun := tensorLieAction
  map_add' := by
    intro K L
    apply LinearMap.ext
    intro V
    apply Subtype.ext
    funext x
    exact tensorLieDerivative_add_generator K L V x
  map_smul' := by
    intro a K
    apply LinearMap.ext
    intro V
    apply Subtype.ext
    funext x
    exact tensorLieDerivative_smul_generator a K V x

theorem tensorLie_generator_basis_eq (b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n))
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    (∑ i, ∑ j, tensorLieDerivative (planeKilling (b i) (b j))
      (tensorLieDerivative (planeKilling (b i) (b j)) V) x) =
      (∑ i, ∑ j, tensorLieDerivative (planeKilling (c i) (c j))
      (tensorLieDerivative (planeKilling (c i) (c j)) V) x) := by
  let v : smoothTensorFields n := ⟨V,(mem_smoothTensorFields V).2 hV⟩
  let ev : Module.End ℝ (smoothTensorFields n) →ₗ[ℝ] End n :=
    { toFun := fun A => (A v).val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let W := Module.End ℝ (smoothTensorFields n)
  let J : W →ₗ[ℝ] W →ₗ[ℝ] W := LinearMap.mk₂ ℝ
    (fun f g => f.comp g)
    (by intro f g h; exact LinearMap.add_comp _ _ _)
    (by intro a f g; exact LinearMap.smul_comp _ _ _)
    (by intro f g h; exact LinearMap.comp_add _ _ _)
    (by intro a f g; exact LinearMap.comp_smul _ _ _)
  have h := congrArg ev (plane_generator_bilinear_basis_eq (tensorLieActionLinear (n := n)) J b c)
  simp only [map_sum] at h
  have hEv (K : End n) : ev (J (tensorLieActionLinear K) (tensorLieActionLinear K)) =
      tensorLieDerivative K (tensorLieDerivative K V) x := rfl
  simpa only [hEv] using h

/-- Identifies the generator in the actual coordinate basis of the spherical
rotation law with the rough covariant Laplacian plus the trace correction. -/
theorem tensorRotation_generator_standard (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ)
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let K := fun i j => planeKilling (e i) (e j)
    (1 / (2*(n : ℝ))) • (∑ i, ∑ j, tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x) =
      roughLapTensorInFrame b V +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x) := by
  let r := Real.sqrt (n : ℝ)
  let z := r⁻¹ • x
  let e : Fin (n+2) → Amb n := Fin.cons z (fun i => b i)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hz : ‖z‖ = 1 := by
    rw [show z = r⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      hx, show Real.sqrt (n : ℝ) = r from rfl, inv_mul_cancel₀ hr]
  have he : Orthonormal ℝ e := by
    change Orthonormal ℝ (Matrix.vecCons z (fun i : Fin (n+1) => (b i : Amb n)))
    refine orthonormal_vecCons_iff.mpr ⟨hz,?_, b.orthonormal⟩
    intro i
    have hb : ⟪x,(b i : Amb n)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
    simp only [z,real_inner_smul_left,hb,mul_zero]
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB (i : Fin (n+2)) : B i = e i :=
    congrFun (OrthonormalBasis.coe_mk he hSpan.ge) i
  dsimp only
  rw [tensorLie_generator_basis_eq (EuclideanSpace.basisFun (Fin (n+2)) ℝ) B hV x]
  simp only [hB]
  exact tensorRotation_generator_adapted hn hV hTan hx hSym b

end YauGap.Geometry
