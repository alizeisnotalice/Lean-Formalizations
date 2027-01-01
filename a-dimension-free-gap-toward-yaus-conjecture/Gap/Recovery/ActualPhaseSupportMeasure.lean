module
public import Gap.Recovery.ActualDyadicScalarCosts

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Real nonnegative integrable stationary density restricted to a Borel
moving set gives a measurable nonnegative mass, even when the moving
sets are not spatially regular. -/
theorem phase_moving_set_integral_measurable {G : X→ℝ} (hG : Measurable G)
    (hGi : Integrable G μ) (hG0 : ∀ᵐ x ∂μ,0≤G x)
    {R : Set (ℝ×X)} (hR : MeasurableSet R) :
    Measurable (fun t=>ENNReal.ofReal (∫ x in {x|(t,x)∈R},G x ∂μ)) := by
  let F := R.indicator (fun z : ℝ×X=>ENNReal.ofReal (G z.2))
  have hF : Measurable F := (hG.comp measurable_snd).ennreal_ofReal.indicator hR
  have hEq (t : ℝ) : ENNReal.ofReal (∫ x in {x|(t,x)∈R},G x ∂μ)=∫⁻ x,F (t,x) ∂μ := by
    let Q : Set X := {x|(t,x)∈R}
    have hQ : MeasurableSet Q := hR.preimage (measurable_const.prodMk measurable_id)
    have hi : Integrable (Q.indicator G) μ := hGi.indicator hQ
    have h0 : ∀ᵐ x ∂μ,0≤Q.indicator G x := hG0.mono fun x hx=>by
      by_cases hxQ:x∈Q
      · rw [Set.indicator_of_mem hxQ];exact hx
      · simp [hxQ]
    change ENNReal.ofReal (∫ x in Q,G x ∂μ)=_
    rw [← integral_indicator hQ,ofReal_integral_eq_lintegral_ofReal hi h0]
    apply lintegral_congr
    intro x
    by_cases hxQ:x∈Q
    · rw [Set.indicator_of_mem hxQ]
      unfold F
      rw [Set.indicator_of_mem (show (t,x)∈R from hxQ)]
    · rw [Set.indicator_of_notMem hxQ,ENNReal.ofReal_zero]
      unfold F
      rw [Set.indicator_of_notMem (show (t,x)∉R from hxQ)]
  have he : (fun t=>ENNReal.ofReal (∫ x in {x|(t,x)∈R},G x ∂μ))=(fun t=>∫⁻ x,F (t,x) ∂μ) := funext hEq
  rw [he]
  exact hF.lintegral_prod_right'

end YauGap.Recovery
