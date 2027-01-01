module
public import Gap.Recovery.ActualRecoveryM26RetainedAssembly

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection RecoveryGradientList
open scoped ENNReal ContDiff Topology

theorem recovery_signed_error_bracket_of_neg {n : ℕ}
    (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ)
    (hη : ∀ i,Measurable (Function.uncurry (η i)))
    (hNeg : ∀ i t,(∫⁻ x,ENNReal.ofReal (max (-L.localRecoveryCharge η i t x) 0) ∂weighted L.ρ)≤
      L.localRecoveryError η i t univ) :
    recoveryBracket L.indices L.weight L.T (fun i t=>
      ENNReal.ofReal ((L.localRecoveryError η i t).real univ+
        ∫ x,max (-L.localRecoveryCharge η i t x) 0 ∂weighted L.ρ))≤
      2*recoveryBracket L.indices L.weight L.T (fun i t=>L.localRecoveryError η i t univ) := by
  rw [← recoveryBracket_const_mul L.indices L.weight L.T (fun i _=>L.localRecoveryError_mass_measurable hη i)]
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [] with t
  let F x := max (-L.localRecoveryCharge η i t x) 0
  have hF : 0≤ᵐ[weighted L.ρ] F := ae_of_all _ fun _=>le_max_right _ _
  have hI : ENNReal.ofReal (∫ x,F x ∂weighted L.ρ)≤L.localRecoveryError η i t univ := by
    by_cases hi : Integrable F (weighted L.ρ)
    · rw [ofReal_integral_eq_lintegral_ofReal hi hF]
      exact hNeg i t
    · rw [integral_undef hi,ENNReal.ofReal_zero]
      exact bot_le
  change ENNReal.ofReal ((L.localRecoveryError η i t univ).toReal+∫ x,F x ∂weighted L.ρ)≤_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg_of_ae hF)]
  exact (add_le_add ENNReal.ofReal_toReal_le hI).trans_eq (two_mul _).symm

theorem recovery_local_error_finite {n : ℕ}
    (L : RecoveryGradientList n ℕ) (hμ : IsProbabilityMeasure (weighted L.ρ))
    (η : ℕ→ℝ→Amb n→ℝ)
    (hη : ∀ i,Measurable (Function.uncurry (η i)))
    (hBox : ∀ i t x,η i t x∈Icc (0:ℝ) 1) (i : ℕ) (t : ℝ) :
    IsFiniteMeasure (L.localRecoveryError η i t) := by
  let _ : IsProbabilityMeasure (weighted L.ρ) := hμ
  let F x := η i t x*|L.b i x-L.f i x|
  have hM : Measurable F :=
    ((hη i).comp (measurable_const.prodMk measurable_id)).mul
      ((L.b_continuous i).sub (L.f_smooth i).continuous).abs.measurable
  have hCont : Continuous (fun x=>|L.b i x-L.f i x|) :=
    ((L.b_continuous i).sub (L.f_smooth i).continuous).abs
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hCont.continuousOn
  have hSup : ∀ᵐ x ∂weighted L.ρ,‖F x‖≤B := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (round_support n)] with x hx
    have hb := hB x (mem_sphere_zero_iff_norm.mpr hx)
    change ‖|L.b i x-L.f i x|‖≤B at hb
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (hBox i t x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hBox i t x).2).trans hb
  have hI : Integrable F (weighted L.ρ) := Integrable.of_bound hM.aestronglyMeasurable B hSup
  refine ⟨?_⟩
  unfold RecoveryGradientList.localRecoveryError
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ x,ENNReal.ofReal (F x) ∂weighted L.ρ)<⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x=>mul_nonneg (hBox i t x).1 (abs_nonneg _))]
  exact ENNReal.ofReal_lt_top

end YauGap.Recovery
