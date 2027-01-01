module

public import Gap.Recovery.WeakPrimitiveTrace
public import Gap.Recovery.BorelNormalHeat
public import Gap.Recovery.WeakDetectorGraph

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The input to the closed detector is the exact scalar potential of
the local charge, at the requested physical time. -/
def closedRecoveryPrimitive (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l)
    {f : Amb n → ℝ} (hf : MemLp f 2 (round n)) : RoundDomain n :=
  roundPrimitiveGraphMap hn hl (hf.toLp f)

/-- Actual trace cancellation for the physical weak Poisson jet,
correction and transported tensor. -/
theorem closedRecoveryTensorGeometry (hn : 0 < n)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    {B : ℝ} (hB : ∀ x,‖x‖ = Real.sqrt n → |ρ x*g x| ≤ B)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    {l : ℝ} (hl : 0 < l) :
    let U := closedRecoveryPrimitive hn hl.le hg₂
    let S := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
    let R := fun x => roundH2Hess U x+normalChargeTensor ρ A g x-S x
    MemLp S 2 (round n) ∧ MemLp R 2 (round n) ∧
      ∀ᵐ x ∂round n, LinearMap.trace ℝ (Amb n) (R x).toLinearMap = 0 := by
  intro U S R
  have hS := tensorRotationHeat_normalCharge_borel hn hl h hg hB
  have hS₂ : MemLp S 2 (round n) := MemLp.of_bound hS.1.aestronglyMeasurable B
    ((round_support n).mono hS.2.1)
  let C := normalChargeTensor ρ A g
  have hCm : Measurable C :=
    (h.1.continuous.measurable.mul hg).smul (continuous_complement h.2.1.continuous).measurable
  have hC₂ : MemLp C 2 (round n) := MemLp.of_bound hCm.aestronglyMeasurable B (by
    filter_upwards [round_support n] with x hx
    apply le_trans _ (hB x hx)
    apply le_of_sq_le_sq _ (abs_nonneg _)
    refine (round_opNorm_sq_le_hsSq _).trans ?_
    change hsSq ((ρ x*g x) • complement A x) ≤ _
    rw [hsSq,map_smul,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1))
  refine ⟨hS₂,((Lp.memLp (roundH2Hess U)).add hC₂).sub hS₂,?_⟩
  filter_upwards [round_support n,roundPrimitiveGraphMap_hessian_trace hn hl hg₂] with x hx hU
  have hSx := hS.2.2 x hx
  have hC : LinearMap.trace ℝ (Amb n) (C x).toLinearMap = ρ x*g x := by
    unfold C normalChargeTensor
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_complement hn hx (h.2.2.2 x hx).2.1,smul_eq_mul,mul_one]
  change LinearMap.trace ℝ (Amb n) ((roundH2Hess U x+C x)-S x).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_add,map_sub,map_add,hC,hSx]
  change LinearMap.trace ℝ (Amb n) (roundH2Hess U x).toLinearMap = _ at hU
  rw [hU]
  ring

end YauGap.Recovery
