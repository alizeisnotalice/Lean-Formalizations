module

public import Gap.Endpoint.TimeClosedPair

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {Ω T V : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
/-- Restriction of a fixed L² test to the moving overlap support
lifts to the physical product L² space. -/
theorem memLp_overlap_lift (μ : Measure Ω) (ν : Measure T) [SFinite μ] [SFinite ν]
    (z : Lp V 2 μ) (S : Set (Ω × T)) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L) :
    MemLp (S.indicator fun y => z y.1) 2 (μ.prod ν) := by
  let W := S.indicator fun y : Ω × T => z y.1
  have hM : StronglyMeasurable W :=
    ((Lp.stronglyMeasurable z).comp_measurable measurable_fst).indicator hS
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
  refine ⟨hM.aestronglyMeasurable.norm.pow 2,(hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Eventually.of_forall fun _ => sq_nonneg _
  have hBi : (fun y : Ω × T => ENNReal.ofReal (‖W y‖^2)) =
      S.indicator (fun y => ENNReal.ofReal (‖z y.1‖^2)) := by
    funext y
    by_cases hy : y ∈ S
    · simp [W,Set.indicator_of_mem hy]
    · simp [W,Set.indicator_of_notMem hy]
  have hm : Measurable (fun y => ENNReal.ofReal (‖W y‖^2)) :=
    ((hM.norm.measurable).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hz := (Lp.memLp z).integrable_norm_pow (p := 2) (by norm_num)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (show
    (∫⁻ x,ENNReal.ofReal L*ENNReal.ofReal (‖z x‖^2) ∂μ)<∞ from ?_)
  · filter_upwards [hO] with x hx
    have hD : MeasurableSet {t : T | (x,t) ∈ S} := hS.preimage (measurable_const.prodMk measurable_id)
    calc
      (∫⁻ t,ENNReal.ofReal (‖W (x,t)‖^2) ∂ν) =
          ENNReal.ofReal (‖z x‖^2)*ν {t : T | (x,t) ∈ S} := by
        simp_rw [congrFun hBi]
        change (∫⁻ t,({t : T | (x,t) ∈ S} : Set T).indicator (fun _ => ENNReal.ofReal (‖z x‖^2)) t ∂ν) = _
        exact lintegral_indicator_const hD _
      _ ≤ _ := by rw [mul_comm (ENNReal.ofReal L)]; exact mul_le_mul' le_rfl hx
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg ‖z x‖)).mp hz.hasFiniteIntegral)

/-- The physical product pairing with a fixed spatial L² field is
absolutely integrable on the full overlap support. -/
theorem overlap_product_inner_integrable (μ : Measure Ω) (ν : Measure T)
    [SFinite μ] [SFinite ν] {F : Ω × T → V} (hF : MemLp F 2 (μ.prod ν))
    (S : Set (Ω × T)) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ y ∂μ.prod ν, y ∉ S → F y=0) (z : Lp V 2 μ) :
    Integrable (fun y : Ω × T => ⟪z y.1,F y⟫_ℝ) (μ.prod ν) := by
  have hz := memLp_overlap_lift μ ν z S hS hO
  refine (L2.integrable_inner (𝕜 := ℝ) (hz.toLp _) (hF.toLp _)).congr ?_
  filter_upwards [hz.coeFn_toLp,hF.coeFn_toLp,hSupp] with y h₁ h₂ hs
  rw [h₁,h₂]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]
  · rw [hs hy,inner_zero_right,inner_zero_right]

/-- Absolute integrability and exact Fubini pairing on the whole moving
time support. The test is any fixed vector of the physical L² space. -/
theorem overlap_time_inner_fubini (μ : Measure Ω) (ν : Measure T)
    [SFinite μ] [SFinite ν] {F : Ω × T → V} (hF : MemLp F 2 (μ.prod ν))
    (S : Set (Ω × T)) (hS : MeasurableSet S) {L : ℝ}
    (hO : ∀ᵐ x ∂μ, ν {t : T | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hSupp : ∀ᵐ y ∂μ.prod ν, y ∉ S → F y=0)
    (z : Lp V 2 μ) (q : T → Lp V 2 μ) (hRep : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    (hW : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ) :
    Integrable (fun t => ⟪z,q t⟫_ℝ) ν ∧
      ⟪z,hW.toLp _⟫_ℝ = ∫ t,⟪z,q t⟫_ℝ ∂ν := by
  have hH := overlap_product_inner_integrable μ ν hF S hS hO hSupp z
  exact time_inner_fubini μ ν z q hRep hW hH (overlap_integral_ae_integrable μ ν hF S hS hO hSupp)

end YauGap.Endpoint
