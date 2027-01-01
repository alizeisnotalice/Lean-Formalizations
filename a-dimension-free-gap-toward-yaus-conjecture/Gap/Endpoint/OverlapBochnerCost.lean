module

public import Gap.Endpoint.ExteriorTimePairing
public import Gap.Recovery.DisplacementMoment

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Mixed Geometry InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {Ω V : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- Pointwise Cauchy–Schwarz in logarithmic time with the precise
active measure, allowing arbitrary Hilbert-valued derivatives. -/
theorem overlap_integral_norm_sq (ν : Measure Ω) (D : Set Ω) (hD : MeasurableSet D)
    {F : Ω → V} (hF : MemLp F 2 ν) {L : ℝ}
    (hL : 0 ≤ L) (hMass : ν D ≤ ENNReal.ofReal L) (hSupp : ∀ᵐ t ∂ν, t ∉ D → F t=0) :
    ‖∫ t,F t ∂ν‖^2 ≤ L*(∫ t,‖F t‖^2 ∂ν) := by
  let ω := ν.restrict D
  have hω : ω univ ≤ ENNReal.ofReal L := by rw [Measure.restrict_apply_univ]; exact hMass
  let : IsFiniteMeasure ω := ⟨hω.trans_lt ENNReal.ofReal_lt_top⟩
  have hR : MemLp F 2 ω := hF.mono_measure Measure.restrict_le_self
  have hNorm : Integrable (fun t => ‖F t‖^2) ν := hF.integrable_norm_pow (p := 2) (by norm_num)
  have hEq : (∫ t,F t ∂ν) = ∫ t,F t ∂ω := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [hSupp] with t ht
    by_cases htD : t ∈ D
    · rw [Set.indicator_of_mem htD]
    · rw [Set.indicator_of_notMem htD,ht htD]
  have hOne : MemLp (fun _ : Ω => (1:ℝ)) 2 ω := memLp_const 1
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hR.norm hOne
  have hM : (∫ _ : Ω,(1:ℝ)^2 ∂ω) = ω.real univ := by simp
  have hE : (∫ t,‖F t‖^2 ∂ω) ≤ ∫ t,‖F t‖^2 ∂ν :=
    setIntegral_le_integral hNorm (Eventually.of_forall fun _ => sq_nonneg _)
  have hM' : ω.real univ ≤ L := by
    rw [measureReal_def,← ENNReal.toReal_ofReal hL]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hω
  have hC : (∫ t,‖F t‖ ∂ω) ≤ Real.sqrt (∫ t,‖F t‖^2 ∂ν)*Real.sqrt L := by
    have hh : (∫ t,‖F t‖ ∂ω) ≤
        Real.sqrt (∫ t,‖F t‖^2 ∂ω)*Real.sqrt (ω.real univ) := by
      simpa only [Pi.mul_apply,abs_of_nonneg (norm_nonneg _),abs_one,mul_one,hM] using hCS
    exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt hE) (Real.sqrt_le_sqrt hM')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm (μ := ω) F).trans hC) 2
  rw [hEq]
  exact hSq.trans_eq (by rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt hL,mul_comm])

omit [CompleteSpace V] in
/-- The full time integral exists as a physical L² field under a
pointwise support overlap. The bound uses the original product energy
and does not depend on the total log-time measure. -/
theorem overlap_integral_memLp {T : Type*} [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T) [SFinite μ] [SFinite ν]
    (F : Ω × T → V) (hF : MemLp F 2 (μ.prod ν)) (S : Set (Ω × T))
    (hS : MeasurableSet S) {L : ℝ} (hL : 0 ≤ L)
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ z ∂μ.prod ν, z ∉ S → F z=0) :
    let W x := ∫ t,F (x,t) ∂ν
    MemLp W 2 μ ∧
      (∫ x,‖W x‖^2 ∂μ) ≤ L*(∫ z,‖F z‖^2 ∂μ.prod ν) := by
  let W x := ∫ t,F (x,t) ∂ν
  let Q x := ∫ t,‖F (x,t)‖^2 ∂ν
  have hWm : AEStronglyMeasurable W μ := hF.aestronglyMeasurable.integral_prod_right'
  have hi := hF.integrable_norm_pow (p := 2) (by norm_num)
  have hQ : Integrable Q μ := hi.integral_prod_left
  have hSl := hi.prod_right_ae
  have hMeas := hF.aestronglyMeasurable.prodMk_left
  have hAE := Measure.ae_ae_of_ae_prod hSupp
  have hI : ∀ᵐ x ∂μ, ‖W x‖^2 ≤ L*Q x := by
    filter_upwards [hO,hSl,hMeas,hAE] with x hx hy hm hs
    let D := {t : T | (x,t) ∈ S}
    have hD : MeasurableSet D := hS.preimage (measurable_const.prodMk measurable_id)
    have hp : MemLp (fun t => F (x,t)) 2 ν := (memLp_two_iff_integrable_sq_norm hm).mpr hy
    exact overlap_integral_norm_sq ν D hD hp hL hx hs
  have hWi : Integrable (fun x => ‖W x‖^2) μ := (hQ.const_mul L).mono'
    (hWm.norm.pow 2) (hI.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm hWm).mpr hWi,?_⟩
  have hB := integral_mono_ae hWi (hQ.const_mul L) hI
  change _ ≤ ∫ x,L*Q x ∂μ at hB
  rw [integral_const_mul] at hB
  have hQprod : (∫ x,Q x ∂μ) = ∫ z,‖F z‖^2 ∂μ.prod ν :=
    (integral_prod (fun z => ‖F z‖^2) hi).symm
  rwa [hQprod] at hB

end YauGap.Endpoint
