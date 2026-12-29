module
public import R532.Gliding.RecurrenceFubini

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

/-- Actual deterministic common jitter choice after the genuine product
probability and Fubini proof. Every central half-cell outside the
measurable exceptional set enjoys all the simultaneous phase inequalities. -/
theorem glide_original_recurrence_selected {α a:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a):
    ∃c:ℝ,0<c ∧ c≤1 ∧ ∀ε>0,∀ᶠ N:ℝ in atTop,
      ∃T:Finset ℚ,T.card=glideRecurrenceH α N ∧ (∀t∈T,(t:ℝ)∈Ioo a (2*a)) ∧
      ∀C:Finset ℤ,∃Z:ℤ→ℝ,(∀i,Z i∈glideJitterInterval) ∧
        ∃E:ℤ→Set ℝ,(∀n,MeasurableSet (E n)) ∧
          (∑n∈C,volume (E n))≤ENNReal.ofReal ε*(C.card:ℝ≥0∞) ∧
          ∀n∈C,∀y∈Set.Icc (1/4:ℝ) (3/4),y∉E n→∃t∈T,
            ∀i∈glideJitterOffsets (glideRecurrenceM c N) n,
              3/4<Real.cos (glideRecurrenceU α N t*|y-((i-n:ℤ):ℝ)-Z i| ^(-α/(1-α))) :=by
  obtain ⟨c,hc,hc₁,hRec⟩:=glide_original_recurrence hα hα₁ ha
  refine ⟨c,hc,hc₁,?_⟩
  intro ε hε
  filter_upwards [hRec ε hε] with N hN
  obtain ⟨T,hTc,hTi,hProb⟩:=hN
  refine ⟨T,hTc,hTi,?_⟩
  intro C
  let β:=α/(1-α)
  let m:=glideRecurrenceM c N
  let U:=fun t:ℚ=>glideRecurrenceU α N t
  obtain ⟨Z,hZ,hE⟩:=glideCell_select_jitter T U C hε (fun n _ y hy=>hProb n y hy)
  let E:=fun n:ℤ=>glideCellBadYs β m n T U Z
  refine ⟨Z,hZ,E,(fun n=>glideCellBadYs_measurable β m n T U Z),hE,?_⟩
  intro n hn y hy hbad
  have hNot:¬∀t∈T,glideCellTest β m n y (U t) Z=0:=by
    intro h
    exact hbad ⟨hy,h⟩
  push_neg at hNot
  obtain ⟨t,ht,hGood⟩:=hNot
  refine ⟨t,ht,?_⟩
  intro i hi
  have H:=glideCell_good_phases hGood i hi
  change 3/4<Real.cos (glideRecurrenceU α N t*|y-((i-n:ℤ):ℝ)-Z i| ^(-α/(1-α)))
  rw [neg_div]
  exact H

end
end R532
