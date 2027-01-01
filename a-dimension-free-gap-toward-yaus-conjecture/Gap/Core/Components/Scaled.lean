module
public import Gap.Core.Components.Sobolev
public import Gap.Core.Transport.SobolevSum

/-! # Normalization by the physical scale for the summed Sobolev estimate -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem normalized_graph {J : JetLp n} (hJ : J ∈ graph n)
    (hf : value J =ᵐ[round n] f) (s : ℝ) :
    VolumeHOne (s⁻¹ • f) (s⁻¹ • differential J) ∧
    (∫ x, (s⁻¹ • f) x ^ 2 + ‖(s⁻¹ • differential J) x‖^2 ∂round n) = (s⁻¹)^2 * ‖J‖^2 := by
  have hv := volumeHOne_congr_ae (graph_sobolev hJ) hf (Filter.EventuallyEq.refl _ _)
  refine ⟨Transport.hOne_smul hv s⁻¹,?_⟩
  rw [← jet_energy,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,mul_add]

end YauGap.Components
