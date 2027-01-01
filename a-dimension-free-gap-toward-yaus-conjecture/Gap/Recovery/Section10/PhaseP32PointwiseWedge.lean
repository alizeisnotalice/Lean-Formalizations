module
public import Gap.Recovery.Section10.ActualPhaseP32ExteriorSlice
@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Heat Selection Moving Mixed
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology
private theorem wedge_scale_left32 {n:ℕ}(a:ℝ)(u v:Amb n):
    wedgeComponents (a • u) v=a • wedgeComponents u v:=by
  unfold wedgeComponents
  rw [←map_smul]
  congr 1
  ext1 z
  change ⟪a • u,z⟫_ℝ • v=a • (⟪u,z⟫_ℝ • v)
  rw [real_inner_smul_left,smul_smul]

theorem phaseP32_three_wedge_bound {n:ℕ}(M a b c:ℝ)(u v w G:Amb n)
    {D:ℝ}(hD:0≤D)(ha:|a|≤D)(hb:|b|≤D)(hc:|c|≤D):
    ‖M • wedgeComponents (a • u+b • v+c • w) G‖^2≤
      4*M^2*D^2*(‖wedgeComponents u G‖^2+‖wedgeComponents v G‖^2+‖wedgeComponents w G‖^2):=by
  rw [wedgeComponents_add_left,wedgeComponents_add_left,wedge_scale_left32,wedge_scale_left32,wedge_scale_left32]
  let X:=a • wedgeComponents u G
  let Y:=b • wedgeComponents v G
  let Z:=c • wedgeComponents w G
  change ‖M • (X+Y+Z)‖^2≤_
  have hN (x y:TensorCoordinates n):‖x+y‖^2≤2*(‖x‖^2+‖y‖^2):=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
      (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])
  have hX:‖X‖^2≤D^2*‖wedgeComponents u G‖^2:=by
    unfold X
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)
  have hY:‖Y‖^2≤D^2*‖wedgeComponents v G‖^2:=by
    unfold Y
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
  have hZ:‖Z‖^2≤D^2*‖wedgeComponents w G‖^2:=by
    unfold Z
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hc 2) (sq_nonneg _)
  have hB:‖X+Y+Z‖^2≤4*D^2*(‖wedgeComponents u G‖^2+‖wedgeComponents v G‖^2+‖wedgeComponents w G‖^2):=by
    calc
      _ ≤ 2*(‖X+Y‖^2+‖Z‖^2):=hN _ _
      _ ≤ 2*(2*(‖X‖^2+‖Y‖^2)+‖Z‖^2):=by linarith only [hN X Y]
      _ ≤ 4*(‖X‖^2+‖Y‖^2+‖Z‖^2):=by nlinarith only [sq_nonneg ‖Z‖]
      _ ≤ _:=by nlinarith only [hX,hY,hZ]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (mul_le_mul_of_nonneg_left hB (sq_nonneg M)).trans_eq (by ring)
end YauGap.Endpoint
