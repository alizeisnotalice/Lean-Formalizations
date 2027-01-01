module
public import Gap.Recovery.ActualPhaseLocalizedBounds
@[expose] public noncomputable section
namespace YauGap.Recovery
open Geometry MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace
variable {n:ℕ}
theorem phase_stationary_weight_cancel (A:End n)(v:Amb n){a:ℝ}(ha:0<a)(ζ:ℝ):
    ENNReal.ofReal (a^2)*ENNReal.ofReal (ζ^2*⟪A (a⁻¹ • v),a⁻¹ • v⟫_ℝ)=
      ENNReal.ofReal (ζ^2)*ENNReal.ofReal ⟪A v,v⟫_ℝ:=by
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [ha.ne']
end YauGap.Recovery
