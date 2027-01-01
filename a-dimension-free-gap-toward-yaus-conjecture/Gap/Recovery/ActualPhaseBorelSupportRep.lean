module
public import Gap.Recovery.ActualPhaseSupportMeasure

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A Borel bounded representative can be supported on the exact good
set and retain its uniform pointwise weight lower bound, because all
originally removed values are almost-everywhere zero. -/
theorem phase_borel_support_representative {m w G : X→ℝ} {a M b : ℝ}
    (hm : AEStronglyMeasurable m μ) (hw : Measurable w) (hG : Measurable G)
    (hM : 0≤M) (hmb : ∀ᵐ x ∂μ,|m x|≤M)
    (hms : ∀ᵐ x ∂μ,w x≤a→m x=0)
    (hGb : ∀ᵐ x ∂μ,a<w x→b≤G x) :
    ∃ u : X→ℝ,Measurable u ∧ u=ᵐ[μ] m ∧ (∀ x,|u x|≤M) ∧
      ∀ x,u x≠0→a<w x ∧ b≤G x := by
  let v := hm.mk m
  have hv : Measurable v := hm.measurable_mk
  let R : Set X := {x|a<w x ∧ b≤G x ∧ |v x|≤M}
  have hR : MeasurableSet R := (measurableSet_lt measurable_const hw).inter
    ((measurableSet_le measurable_const hG).inter (measurableSet_le (continuous_abs.measurable.comp hv) measurable_const))
  let u := R.indicator v
  refine ⟨u,hv.indicator hR,?_,?_,?_⟩
  · filter_upwards [hm.ae_eq_mk,hmb,hms,hGb] with x hx hb hs hl
    change m x=v x at hx
    by_cases hw:a<w x
    · have hxR : x∈R := ⟨hw,hl hw,by rwa [← hx]⟩
      rw [show u x=v x from Set.indicator_of_mem hxR _]
      exact hx.symm
    · have hxR:x∉R := fun h=>hw h.1
      rw [show u x=0 from Set.indicator_of_notMem hxR _]
      exact (hs (le_of_not_gt hw)).symm
  · intro x
    by_cases hx:x∈R
    · rw [show u x=v x from Set.indicator_of_mem hx _];exact hx.2.2
    · rw [show u x=0 from Set.indicator_of_notMem hx _,abs_zero];exact hM
  · intro x hx
    have hxR:x∈R := by
      by_contra h
      exact hx (Set.indicator_of_notMem h _)
    exact ⟨hxR.1,hxR.2.1⟩

end YauGap.Recovery
