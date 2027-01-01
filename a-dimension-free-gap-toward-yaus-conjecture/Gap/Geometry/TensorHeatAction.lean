module

public import Gap.Angular.RotationHeat
public import Gap.Geometry.TensorHeatCorrection

/-! # The actual rotation heat averages on scalar and symmetric tensor fields -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- The orthogonal group in the continuous endomorphism algebra of the
ambient Euclidean space. -/
abbrev TensorRotationGroup (n : ℕ) := unitary (End n)

/-- The heat law on ambient rotations with the metric normalization of the
radius-√n sphere. -/
def tensorHeatLaw (n : ℕ) (hn : 0 < n) (t : NNReal) :
    Measure (TensorRotationGroup n) :=
  rotationHeatProbability (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
    (n : ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) t

instance tensorHeatLaw_probability (hn : 0 < n) (t : NNReal) :
    IsProbabilityMeasure (tensorHeatLaw n hn t) := by
  unfold tensorHeatLaw
  infer_instance

/-- Rotate the inputs and the value of a tensor as dictated by pullback by
an ambient orthogonal transformation. -/
def rotateTensor (g : TensorRotationGroup n) (V : Amb n → End n) (x : Amb n) : End n :=
  (star g : End n) * V ((g : End n) x) * (g : End n)

theorem rotateTensor_apply (g : TensorRotationGroup n) (V : Amb n → End n)
    (x w : Amb n) :
    rotateTensor g V x w = (star g : End n) (V ((g : End n) x) ((g : End n) w)) := rfl

/-- The scalar average with the same geometric rotation law. -/
def scalarRotationHeat (hn : 0 < n) (t : NNReal) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ g : TensorRotationGroup n, f ((g : End n) x) ∂tensorHeatLaw n hn t

/-- Rotation heat of a tensor is a genuine Bochner average of orthogonal
conjugates of its values, with probability measure on the compact group. -/
def tensorRotationHeat (hn : 0 < n) (t : NNReal) (V : Amb n → End n) (x : Amb n) : End n :=
  ∫ g : TensorRotationGroup n, rotateTensor g V x ∂tensorHeatLaw n hn t

theorem continuous_rotateTensor {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    Continuous (fun g : TensorRotationGroup n => rotateTensor g V x) := by
  have hG : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hGx : Continuous (fun g : TensorRotationGroup n => (g : End n) x) :=
    hG.clm_apply continuous_const
  have hS : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hG
  exact (hS.mul (hV.comp hGx)).mul hG

theorem rotateTensor_integrable (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    Integrable (fun g : TensorRotationGroup n => rotateTensor g V x) (tensorHeatLaw n hn t) :=
  (continuous_rotateTensor hV x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The ambient trace agrees with the trace on the sphere for tangent
tensors and is unchanged by each term of the rotation average. -/
theorem rotateTensor_trace (g : TensorRotationGroup n) (V : Amb n → End n) (x : Amb n) :
    LinearMap.trace ℝ (Amb n) (rotateTensor g V x).toLinearMap =
      LinearMap.trace ℝ (Amb n) (V ((g : End n) x)).toLinearMap := by
  let G := Unitary.linearIsometryEquiv g
  have hTr := LinearMap.trace_conj' (V (G x)).toLinearMap G.symm.toLinearEquiv
  have hOp : (rotateTensor g V x).toLinearMap =
      G.symm.toLinearEquiv.conj (V (G x)).toLinearMap := by
    apply LinearMap.ext
    intro y
    rfl
  exact hOp ▸ hTr

theorem tensorRotationHeat_trace (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x : Amb n) :
    LinearMap.trace ℝ (Amb n) (tensorRotationHeat hn t V x).toLinearMap =
      scalarRotationHeat hn t (fun y => LinearMap.trace ℝ (Amb n) (V y).toLinearMap) x := by
  let ℓ : End n →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)
  let L := ℓ.toContinuousLinearMap
  have hI := L.integral_comp_comm (rotateTensor_integrable hn t hV x)
  change L (∫ g, rotateTensor g V x ∂tensorHeatLaw n hn t) = _
  rw [← hI]
  apply integral_congr_ae
  exact ae_of_all _ fun g => rotateTensor_trace g V x

theorem rotateTensor_pair (g : TensorRotationGroup n) (V : Amb n → End n)
    (x u v : Amb n) :
    ⟪u, rotateTensor g V x v⟫_ℝ =
      ⟪(g : End n) u, V ((g : End n) x) ((g : End n) v)⟫_ℝ := by
  let G := Unitary.linearIsometryEquiv g
  have he := G.inner_map_map u (G.symm (V (G x) (G v)))
  rw [G.apply_symm_apply] at he
  exact he.symm

theorem tensorRotationHeat_pair (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (x u v : Amb n) :
    ⟪u, tensorRotationHeat hn t V x v⟫_ℝ =
      ∫ g : TensorRotationGroup n, ⟪(g : End n) u, V ((g : End n) x) ((g : End n) v)⟫_ℝ
        ∂tensorHeatLaw n hn t := by
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  change L (∫ g, rotateTensor g V x ∂tensorHeatLaw n hn t) = _
  rw [← L.integral_comp_comm (rotateTensor_integrable hn t hV x)]
  apply integral_congr_ae
  exact ae_of_all _ fun g => rotateTensor_pair g V x u v

theorem tensorRotationHeat_radial (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hTan : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → V y y = 0) :
    tensorRotationHeat hn t V x x = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [tensorRotationHeat_pair hn t hV, inner_zero_right]
  have h0 : (fun g : TensorRotationGroup n => ⟪(g : End n) u, V ((g : End n) x) ((g : End n) x)⟫_ℝ) =
      fun _ => 0 := by
    funext g
    rw [hTan ((g : End n) x) (by rwa [Unitary.norm_map]), inner_zero_right]
  rw [h0, integral_zero]

theorem tensorRotationHeat_symmetric (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ u v, ⟪u,V z v⟫_ℝ = ⟪v,V z u⟫_ℝ)
    (u v : Amb n) : ⟪u,tensorRotationHeat hn t V x v⟫_ℝ = ⟪v,tensorRotationHeat hn t V x u⟫_ℝ := by
  rw [tensorRotationHeat_pair hn t hV, tensorRotationHeat_pair hn t hV]
  apply integral_congr_ae
  exact ae_of_all _ fun g => hSym _ (by rwa [Unitary.norm_map]) _ _

theorem tensorRotationHeat_positive (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hPos : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ u, 0 ≤ ⟪u,V z u⟫_ℝ)
    (u : Amb n) : 0 ≤ ⟪u,tensorRotationHeat hn t V x u⟫_ℝ := by
  rw [tensorRotationHeat_pair hn t hV]
  exact integral_nonneg fun g => hPos _ (by rwa [Unitary.norm_map]) _

end YauGap.Geometry
