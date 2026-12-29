module
public import R532.ActualAnnularSquareGrid

@[expose] public section
namespace R532
open Set MeasureTheory
noncomputable section

/-- Exact measurable argmax from a finite, nonempty list. No global
measurable-selection principle is needed for the sharp frequency cuts. -/
theorem annular_measurable_argmax {X I:Type*}[MeasurableSpace X][MeasurableSpace I]
    (v:I→X→ℝ)(hv:∀i,Measurable (v i))(L:List I)(i₀:I):
    ∃f:X→I,Measurable f ∧(∀x,f x∈i₀::L)∧
      (∀x i,i∈i₀::L→v i x≤v (f x) x) ∧ Measurable (fun x=>v (f x) x):=by
  induction L with
  | nil=>exact ⟨fun _=>i₀,measurable_const,by simp,by simp,hv i₀⟩
  | cons j L ih=>
    obtain ⟨f,hf,hmem,hmax,hvF⟩:=ih
    let A:Set X:={x|v j x≥v (f x) x}
    have hA:MeasurableSet A:=measurableSet_le hvF (hv j)
    let g:=A.piecewise (fun _=>j) f
    refine ⟨g,Measurable.piecewise hA measurable_const hf,?_,?_,?_⟩
    · intro x
      unfold g
      by_cases h:x∈A
      · simp [h]
      · have H:=hmem x
        simp only [List.mem_cons] at H ⊢
        rw[piecewise_eq_of_notMem A _ _ h]
        tauto
    · intro x i hi
      have h0: i=j ∨ i∈i₀::L:=by simpa [or_comm,or_left_comm] using hi
      unfold g
      by_cases h:x∈A
      · rw[piecewise_eq_of_mem A _ _ h]
        rcases h0 with rfl|h0
        · exact le_rfl
        · exact (hmax x i h0).trans h
      · rw[piecewise_eq_of_notMem A _ _ h]
        rcases h0 with rfl|h0
        · exact le_of_lt (lt_of_not_ge h)
        · exact hmax x i h0
    · have he:(fun x=>v (g x) x)=A.piecewise (v j) (fun x=>v (f x) x):=by
        funext x
        unfold g
        by_cases h:x∈A <;> simp[h]
      rw[he]
      exact Measurable.piecewise hA (hv j) hvF

end
end R532
