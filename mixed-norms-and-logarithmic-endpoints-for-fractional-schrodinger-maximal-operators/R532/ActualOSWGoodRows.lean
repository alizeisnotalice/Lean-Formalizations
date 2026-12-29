module
public import R532.ActualOSWPhysicalTube

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def oswGoodRows (ν:Measure ℂ)(H:Set (ℂ × ℂ))(τ:ℝ):Set ℂ:=
  {x| ENNReal.ofReal τ  ≤  ν ({y | (x,y)∈H})}

/-- Genuine product-law row mass selection. No lower bound on a
conditional distribution is assumed: it follows by Fubini and
the complement section estimate from the actual two-point law. -/
theorem oswGoodRows_mass (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {H:Set (ℂ × ℂ)}(hH:MeasurableSet H){τ:ℝ}(hτ:0  ≤  τ)
    (h2:2*τ  ≤  (μ.prod ν).real H):
    MeasurableSet (oswGoodRows ν H τ) ∧ τ  ≤  μ.real (oswGoodRows ν H τ):=by
  let A:=oswGoodRows ν H τ
  have hA:MeasurableSet A:=measurableSet_le measurable_const (measurable_measure_prodMk_left hH)
  let E:=H∩(Prod.fst ⁻¹' Aᶜ)
  have hE:MeasurableSet E:=hH.inter (hA.compl.preimage measurable_fst)
  have hSmall:∀x:ℂ,ν (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal τ:=by
    intro x
    by_cases hx:x∈A
    · have he:Prod.mk x ⁻¹' E=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact hy.2 hx
      rw [he,measure_empty]
      exact zero_le
    · have hlt:ν ({y|(x,y)∈H})<ENNReal.ofReal τ:=lt_of_not_ge hx
      have hSub:Prod.mk x ⁻¹' E ⊆ {y|(x,y)∈H}:=fun y hy=>hy.1
      exact (measure_mono hSub).trans hlt.le
  have hSmall':(μ.prod ν) E ≤ ENNReal.ofReal τ:=by
    rw [Measure.prod_apply hE]
    calc
      _  ≤  ∫⁻ _x:ℂ,ENNReal.ofReal τ∂μ:=lintegral_mono hSmall
      _ = _:=by rw [lintegral_const,measure_univ,mul_one]
  have hReal:(μ.prod ν).real E  ≤  τ:=by
    simpa only [Measure.real,ENNReal.toReal_ofReal hτ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hSmall'
  have hSub:H ⊆ (A ×ˢ (univ:Set ℂ))∪E:=by
    intro p hp
    by_cases hh:p.1∈A
    · exact Or.inl ⟨hh,Set.mem_univ _⟩
    · exact Or.inr ⟨hp,hh⟩
  have hProd:(μ.prod ν).real (A ×ˢ (univ:Set ℂ))=μ.real A:=by
    simp [measureReal_prod_prod,Measure.real,measure_univ]
  have hTotal:(μ.prod ν).real H ≤ μ.real A+τ:=by
    calc
      _  ≤  (μ.prod ν).real ((A ×ˢ (univ:Set ℂ))∪E):=measureReal_mono hSub
      _  ≤  _:= (measureReal_union_le _ _).trans (by rw [hProd]; exact add_le_add le_rfl hReal)
  exact ⟨hA,by linarith⟩

end
end R532
