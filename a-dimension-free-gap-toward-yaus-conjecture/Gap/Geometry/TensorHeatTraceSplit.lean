module

public import Gap.Geometry.TensorHeatSemigroup

/-! # The trace decomposition of the rotation heat on the sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- Inverting the explicit trace restoration in the rotation formula. This
uses the genuine rotation heat. Identifying the resulting operators with
rough heat additionally requires identifying their geometric generator. -/
def undoRotationTrace (hn : 0 < n) (t : NNReal) (V : Amb n → End n) (p : Amb n → ℝ)
    (x : Amb n) : End n :=
  let m := (n : ℝ) + 1
  let q := Real.exp (2*m*(t : ℝ)/n)
  q • tensorRotationHeat hn t V x + ((1-q) * m⁻¹ * scalarRotationHeat hn t p x) • proj x

theorem undoRotationTrace_contDiff (hn : 0 < n) (t : NNReal) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) {p : Amb n → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (undoRotationTrace hn t V p) :=
  ((tensorRotationHeat_contDiff hn t hV).const_smul _).add
    ((contDiff_const.mul (scalarRotationHeat_contDiff hn t hp)).smul contDiff_proj)

theorem restore_undoRotationTrace (hn : 0 < n) (t : NNReal) (V : Amb n → End n)
    (p : Amb n → ℝ) (x : Amb n) :
    restoreRotationTrace (t : ℝ) (undoRotationTrace hn t V p) (scalarRotationHeat hn t p) x =
      tensorRotationHeat hn t V x := by
  let m := (n : ℝ) + 1
  let k := (2*m*(t : ℝ)/n : ℝ)
  let R := tensorRotationHeat hn t V x
  let P := proj x
  let w := scalarRotationHeat hn t p x
  have hq : Real.exp (-k) * Real.exp k = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  change Real.exp (-k) • (Real.exp k • R + ((1-Real.exp k) * m⁻¹ * w) • P) +
    ((1-Real.exp (-k)) * m⁻¹ * w) • P = R
  rw [smul_add, smul_smul, smul_smul, hq, one_smul, add_assoc]
  have hz : Real.exp (-k) * ((1-Real.exp k) * m⁻¹ * w) +
      (1-Real.exp (-k)) * m⁻¹ * w = 0 := by
    linear_combination -(m⁻¹ * w) * hq
  have hM : (Real.exp (-k) * ((1-Real.exp k) * m⁻¹ * w)) • P +
      ((1-Real.exp (-k))*m⁻¹*w) • P = (0 : End n) := by
    rw [← add_smul (Real.exp (-k) * ((1-Real.exp k)*m⁻¹*w))
      ((1-Real.exp (-k))*m⁻¹*w) P, hz, zero_smul]
  rw [hM, add_zero]

theorem undoRotationTrace_hasTrace (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : Continuous V) {p : Amb n → ℝ}
    (hp : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → LinearMap.trace ℝ (Amb n) (V x).toLinearMap = p x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    LinearMap.trace ℝ (Amb n) (undoRotationTrace hn t V p x).toLinearMap =
      scalarRotationHeat hn t p x := by
  have hT : LinearMap.trace ℝ (Amb n) (tensorRotationHeat hn t V x).toLinearMap =
      scalarRotationHeat hn t p x := by
    rw [tensorRotationHeat_trace hn t hV]
    apply integral_congr_ae
    exact ae_of_all _ fun g => hp _ (by rwa [Unitary.norm_map])
  simp only [undoRotationTrace, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, trace_proj hn hx, hT, smul_eq_mul]
  have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem vectorRotationHeat_congr_sphere (hn : 0 < n) (t : NNReal)
    {Y Z : Amb n → Amb n} (h : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → Y x = Z x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    vectorRotationHeat hn t Y x = vectorRotationHeat hn t Z x := by
  apply integral_congr_ae
  exact ae_of_all _ fun g => by
    change (star g : End n) (Y ((g : End n) x)) = (star g : End n) (Z ((g : End n) x))
    rw [h _ (by rwa [Unitary.norm_map])]

/-- The exact divergence of the inverse-corrected rotation heat when the
original tensor divergence equals the gradient of p. This statement uses the
same physical sphere and the original global p. -/
theorem undoRotationTrace_divergence (hn : 0 < n) (t : NNReal)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) {p : Amb n → ℝ} (hp : ContDiff ℝ ∞ p)
    (hDiv : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → divTensor V x = gradS p x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (undoRotationTrace hn t V p) x =
      roughDivergenceFactor n (t : ℝ) • gradS (scalarRotationHeat hn t p) x := by
  let m := (n : ℝ) + 1
  let q := Real.exp (2*m*(t : ℝ)/n)
  let U := tensorRotationHeat hn t V
  let w := scalarRotationHeat hn t p
  have hw : ContDiff ℝ ∞ w := scalarRotationHeat_contDiff hn t hp
  have hwP : ContDiff ℝ ∞ (fun y => w y • proj y) := hw.smul contDiff_proj
  change divTensor (fun y => q • U y + ((1-q)*m⁻¹ * w y) • proj y) x = _
  have hE : (fun y => q • U y + ((1-q)*m⁻¹ * w y) • proj y) =
      fun y => q • U y + ((1-q)*m⁻¹) • (w y • proj y) := by
    funext y
    rw [smul_smul]
  have hU := tensorRotationHeat_contDiff hn t hV
  have hd : divTensor U x = gradS w x := by
    rw [show U = tensorRotationHeat hn t V from rfl, divTensor_rotationHeat hn t hV,
      vectorRotationHeat_congr_sphere hn t hDiv hx]
    exact (gradS_rotationHeat hn t hp x).symm
  rw [hE, divTensor_add_smul hU hwP, hd, divTensor_scalar_metric hn hw hx, ← add_smul]
  congr 1
  change q + (1-q)*m⁻¹ = m⁻¹ + (1-m⁻¹)*q
  ring

end YauGap.Geometry
