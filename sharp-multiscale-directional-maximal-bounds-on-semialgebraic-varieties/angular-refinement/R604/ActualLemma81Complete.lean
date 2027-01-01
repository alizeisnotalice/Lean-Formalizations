module
public import R604.ActualConflictLemma81
public import R604.ActualLemma22ExactLengths

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u

/-- The abstract counting statement of original Lemma 8.1, all
three bounds in the same actual indexed-mark model. The constants
are explicit polynomials in the original per-object mark and
change budget B. The pairwise hypothesis is exactly the original
existence/order/equality change hypothesis, and is not a moment
estimate. The per-object priorities are genuinely independent
continuous uniform variables; permanent sentinels and gaps of
zero geometric height remain in the ordered mark graph. -/
theorem actual_lemma_8_1_complete (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{Ω:Type u}[MeasurableSpace Ω]{r B L:ℕ}
      (D:BorelHeightMarkFamily Ω B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hr:0<r)
      (hOld:∀H:Finset (Fin r),∀x:H→Ω×ℝ,D.heightChangeBudget H x L B)
      (hFull:∀x:Fin r→Ω×ℝ,∀y:Fin r→Ω×ℝ,
        D.heightChangeBudget (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=>fullMarkSample x y i.val) L B),
      let D':=D.priorityFamily
      let ρ:=μ.prod conflictUniformPriority
      let ν:=Measure.pi (fun _:Fin r=>ρ)
      let p:=fun (x:Fin r→Ω×ℝ) (c:MarkSegmentName (Fin r) L B)=>ρ (D'.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) c)
      (∀x:Fin r→Ω×ℝ,
        (D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>x i.val)).card≤
          conflictSegmentCountBound B B r)∧
      (∫⁻x:Fin r→Ω×ℝ,∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>x i.val),
        p x c^b∂ν)≤(conflictSegmentCountBound B B 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b)∧
      (∫⁻z:(Fin r→Ω×ℝ)×(Fin r→Ω×ℝ),∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>z.1 i.val),
        (D'.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b ∂ν.prod ν)≤
        (conflictSegmentCountBound B (3*B) 1:ℝ≥0∞)*(conflictSegmentCountBound B B 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b):=by
  obtain ⟨C,hC,H⟩:=actual_conflict_lemma81.{u} b hb
  refine ⟨C,hC,?_⟩
  intro Ω _ r B L D μ _ hr hOld hFull
  dsimp only
  refine ⟨?_,H D μ hr hOld hFull⟩
  intro x
  have h:=D.priorityFamily.actual_count (Finset.univ:Finset (Fin r)) (fun i=>x i.val)
    (D.changeBudget_of_height Finset.univ _ (hOld Finset.univ _))
  simpa only [Finset.card_univ,Fintype.card_fin] using h

theorem actual_lemma_8_1_count_polynomial (B r:ℕ):
    conflictSegmentCountBound B B r≤conflictSegmentCountBound B B 1*(1+r)^2:=by
  exact conflictSegmentCountBound_quadratic B B r

end
end R604
