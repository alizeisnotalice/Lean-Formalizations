module

public import Gap.Angular.SampledCurlSource
public import Gap.Core.Transfer.Instant
public import Gap.Geometry.RoundRoughSemigroup

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Transfer YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

noncomputable def chargeGradientSource (ρ : Amb n → ℝ) (A : Amb n → End n)
    (g : Amb n → ℝ) : Amb n → Amb n := fun x ↦ ρ x • A x (gradS g x)

theorem normalChargeTensor_div (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divTensor (normalChargeTensor ρ A g) x =
      gradS (ρ*g) x-chargeGradientSource ρ A g x := by
  let U := fun y ↦ (ρ y*g y) • proj y
  let V := fun y ↦ (ρ y*g y) • A y
  have hU : ContDiff ℝ ∞ U := (h.1.mul hg).smul contDiff_proj
  have hV : ContDiff ℝ ∞ V := (h.1.mul hg).smul h.2.1
  have he : normalChargeTensor ρ A g = fun y ↦ (1:ℝ) • U y+(-1:ℝ) • V y := by
    funext y
    simp only [normalChargeTensor,complement,one_smul,neg_one_smul,U,V]
    module
  rw [he,divTensor_add_smul hU hV,one_smul,neg_one_smul]
  have hMetric : divTensor U x = gradS (ρ*g) x := divTensor_scalar_metric hn (h.1.mul hg) hx
  have hStress : divTensor V x = chargeGradientSource ρ A g x :=
    round_div_weighted_chargeStress hn h hg hx
  rw [hMetric,hStress,sub_eq_add_neg]

noncomputable def localHeatCorrectedTensor (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s l : ℝ} (hs : 0 < s) (hl : 0 < l) :
    Amb n → End n :=
  s • hessS (primitiveAt hn (h.1.mul hg) hs hl) + normalChargeTensor ρ A g -
    tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)

theorem normalChargeTensor_trace (hn : 0 < n) (h : SmoothPair ρ A) (g : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundTensorTrace (normalChargeTensor ρ A g) x = ρ x*g x := by
  simp [roundTensorTrace,normalChargeTensor,ContinuousLinearMap.toLinearMap_smul,
    map_smul,trace_complement hn hx (h.2.2.2 x hx).2.1]

/-- The trace of the genuine corrected local heat tensor vanishes on
the sphere, by the scalar primitive and the trace of rotational heat. -/
theorem localHeatCorrectedTensor_trace_zero (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) {s l : ℝ} (hs : 0 < s) (hl : 0 < l)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    roundTensorTrace (localHeatCorrectedTensor hn h hg hs hl) x = 0 := by
  let H := primitiveAt hn (h.1.mul hg) hs hl
  let P := normalChargeTensor ρ A g
  let Q := tensorRotationHeat hn l.toNNReal P
  have ht : roundTensorTrace Q x = scalarRotationHeat hn l.toNNReal (ρ*g) x := by
    change LinearMap.trace ℝ (Amb n) (Q x).toLinearMap = _
    rw [tensorRotationHeat_trace hn l.toNNReal (normalChargeTensor_smooth h hg).continuous x]
    exact scalarRotationHeat_congr_round hn l.toNNReal (fun y hy ↦ normalChargeTensor_trace hn h g hy) hx
  have hlap : (ρ*g) x - scalarRotationHeat hn l.toNNReal (ρ*g) x = -s*lapS H x :=
    primitiveAt_lap hn (h.1.mul hg) hs hl hx
  have hP : roundTensorTrace P x = ρ x*g x := normalChargeTensor_trace hn h g hx
  change LinearMap.trace ℝ (Amb n) (((s • hessS H x + P x)-Q x).toLinearMap) = 0
  rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul,map_sub,map_add,map_smul]
  change s*lapS H x + roundTensorTrace P x - roundTensorTrace Q x = 0
  rw [hP,ht]
  change ρ x*g x-scalarRotationHeat hn l.toNNReal (ρ*g) x = _ at hlap
  linarith only [hlap]

end YauGap.Geometry
