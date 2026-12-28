module
public import R564R566.ParameterPairing
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

def diskPhase (z:ℂ) : ComplexDisk :=
  ⟨z / (‖z‖:ℂ),by
    change dist (z / (‖z‖:ℂ)) 0 ≤ 1
    rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
    by_cases hz:z=0
    · simp [hz]
    · rw [div_self (norm_ne_zero_iff.mpr hz)]⟩

theorem diskPhase_measurable : Measurable diskPhase := by
  apply Measurable.subtype_mk
  exact measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)

theorem diskPhase_inner (z:ℂ) : z * star (diskPhase z:ℂ) = (‖z‖:ℂ) := by
  by_cases hz:z=0
  · simp [diskPhase,hz]
  change z * star (z / (‖z‖:ℂ))=_
  rw [star_div₀,show star (‖z‖:ℂ)=(‖z‖:ℂ) by simp,←mul_div_assoc]
  rw [show z * star z=(‖z‖:ℂ)^2 by exact RCLike.mul_conj z]
  rw [pow_two,mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]

variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]

theorem phasePairing_integral_norm (g:ParameterL2 μ) :
    ⟪phaseLp μ (fun x=>diskPhase (g x)) (diskPhase_measurable.comp (Lp.stronglyMeasurable g).measurable),g⟫_ℂ =
      ((∫ x,‖g x‖ ∂μ):ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phaseLp_coe μ (fun x=>diskPhase (g x))
    (diskPhase_measurable.comp (Lp.stronglyMeasurable g).measurable)] with x hx
  simp only [RCLike.inner_apply,hx]
  exact diskPhase_inner (g x)

end PTZ.R564R566
