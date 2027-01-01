module

public import Gap.Geometry.TensorHeatGeneratorContinuity

/-! # The differential equation of round rotation heat on symmetric tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n : ℕ}

/-- The true rotation heat preserves tangency in both tensor slots. -/
theorem tensorRotationHeat_tangent (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) (hTan : TangentRoundTensor V)
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V z b⟫_ℝ = ⟪b,V z a⟫_ℝ) :
    TangentRoundTensor (tensorRotationHeat hn t V) := by
  intro z hz
  have hRad := tensorRotationHeat_radial hn t hV hz (fun y hy => (hTan y hy).1)
  refine ⟨hRad, fun y => ?_⟩
  rw [real_inner_comm, tensorRotationHeat_symmetric hn t hV hz hSym, hRad, inner_zero_right]

private theorem tensorRotationHeat_pair_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : Continuous V) (x u v : Amb n) :
    Continuous (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) := by
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  exact L.continuous.comp (tensorHeatLaw_integral_continuous hn (continuous_rotateTensor hV x))

set_option maxHeartbeats 400000 in
theorem round_tensor_heat_derivative_right (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V z b⟫_ℝ = ⟪b,V z a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,tensorCasimirField (tensorRotationHeat hn (Real.toNNReal s) V) x v⟫_ℝ
      (Ici s) s := by
  let W := tensorRotationHeat hn (Real.toNNReal s) V
  have hW : ContDiff ℝ ∞ W := tensorRotationHeat_contDiff hn _ hV
  have hTanW : TangentRoundTensor W := tensorRotationHeat_tangent hn _ hV.continuous hTan hSym
  have hSymW : ∀ a b, ⟪a,W x b⟫_ℝ = ⟪b,W x a⟫_ℝ :=
    tensorRotationHeat_symmetric hn _ hV.continuous hx hSym
  have hD := round_tensor_heat_derivative_at_zero hn hW hTanW hx hSymW u v
  rw [← tensorCasimirField_eq_rough hn hW hTanW hx hSymW] at hD
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap : MapsTo (fun t => t-s) (Ici s) (Ici 0) := fun t ht => sub_nonneg.mpr ht
  have hC := hD.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero, one_smul] at hC
  have he : EqOn
      ((fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) W x v⟫_ℝ) ∘ (fun t => t-s))
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) (Ici s) := by
    intro t ht
    have ht' : 0 ≤ t-s := sub_nonneg.mpr ht
    have h := tensorRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hV.continuous x
    rw [← Real.toNNReal_add hs ht', show s+(t-s)=t by ring] at h
    change ⟪u,tensorRotationHeat hn (Real.toNNReal (t-s)) (tensorRotationHeat hn (Real.toNNReal s) V) x v⟫_ℝ =
      ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ
    rw [h]
  exact hC.congr he.symm (he self_mem_Ici).symm

/-- The genuine round group heat satisfies its tensor equation at each positive
time, with the intrinsic rough Laplacian and the exact trace correction. -/
theorem round_tensor_heat_derivative (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V z b⟫_ℝ = ⟪b,V z a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n) {s : ℝ} (hs : 0 < s) :
    let W := tensorRotationHeat hn (Real.toNNReal s) V
    HasDerivAt
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,(roughLapTensor W x +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (W x).toLinearMap • proj x - ((n : ℝ)+1) • W x)) v⟫_ℝ s := by
  let F := fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let D := fun t : ℝ => L (tensorCasimirField (tensorRotationHeat hn (Real.toNNReal t) V) x)
  have hcF : Continuous F := tensorRotationHeat_pair_continuous hn hV.continuous x u v
  have hcD : Continuous D := L.continuous.comp (tensorCasimirField_heat_time_continuous hn hV x)
  have hInt (r : ℝ) (hr : 0 ≤ r) : (∫ y in 0..r, D y) = F r - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr hcF.continuousOn
      (fun y hy => (round_tensor_heat_derivative_right hn hV hTan hSym hx u v hy.1.le).mono
        (fun _ hz => hz.le)) (hcD.intervalIntegrable 0 r)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcD.intervalIntegrable 0 s) hcD.aestronglyMeasurable.stronglyMeasurableAtFilter hcD.continuousAt
  have hdc := hd.add_const (F 0)
  have he : (fun t => (∫ y in 0..t, D y) + F 0) =ᶠ[𝓝 s] F := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [hInt t (mem_Ioi.mp ht).le, sub_add_cancel]
  have hP := hdc.congr_of_eventuallyEq he.symm
  let W := tensorRotationHeat hn (Real.toNNReal s) V
  have hW : ContDiff ℝ ∞ W := tensorRotationHeat_contDiff hn _ hV
  have hTanW : TangentRoundTensor W := tensorRotationHeat_tangent hn _ hV.continuous hTan hSym
  have hSymW : ∀ a b, ⟪a,W x b⟫_ℝ = ⟪b,W x a⟫_ℝ :=
    tensorRotationHeat_symmetric hn _ hV.continuous hx hSym
  have hVal : D s = ⟪u,(roughLapTensor W x +
      (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (W x).toLinearMap • proj x - ((n : ℝ)+1) • W x)) v⟫_ℝ := by
    change L (tensorCasimirField W x) = _
    rw [tensorCasimirField_eq_rough hn hW hTanW hx hSymW]
    rfl
  rw [hVal] at hP
  exact hP

end YauGap.Geometry
