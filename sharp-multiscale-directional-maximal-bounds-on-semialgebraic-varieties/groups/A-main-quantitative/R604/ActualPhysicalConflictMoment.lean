module
public import R604.ActualPhysicalHeightChanges
public import R604.ActualConflictSeparateChanges

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

def physicalSegmentCountPoly (n s:ℕ)(mult:ℕ):ℕ[X]:=
  let B:=s*(n+1)^2
  Polynomial.C (2+B)+Polynomial.C (3*(2+B)*mult+4*(2+B)^2*mult)*physicalMarkChangeBudgetPoly n s

theorem physicalSegmentCountPoly_eval (n s E mult:ℕ):
    (physicalSegmentCountPoly n s mult).eval E=conflictSegmentCountBound (s*(n+1)^2)
      (mult*(physicalMarkChangeBudgetPoly n s).eval E) 1:=by
  simp [physicalSegmentCountPoly,conflictSegmentCountBound]
  ring

/-- Original second conflict moment (b=4/3) on the actual prepared
semialgebraic two-dimensional cell's ordered base columns, with
a true independent spectral sample and independent continuous priority.
No upper bound for the geometry change count is assumed. -/
theorem actual_physical_conflict_four_thirds {n s:ℕ}:
    ∃C:ℝ≥0∞,C≠⊤∧∀{E L r:ℕ}
      (P:SamplingPreparedCell 1 n s E ℕ)(hy:∀j<L,P.y j 0<P.y (j+1) 0)
      (f:AmbientL2 n)(hf:f≠0)(hr:0<r),
      let B:=s*(n+1)^2
      let R:=(actualPhysicalRootMarks P.a P.c P.D P.hac).priorityFamily
      let ρ:Measure (Ambient n×ℝ):=(actualSpectralProbability f).prod conflictUniformPriority
      let ν:=Measure.pi (fun _:Fin r=>ρ)
      let p:=fun (x:Fin r→Ambient n×ℝ)(a:MarkSegmentName (Fin r) L B)=>ρ (R.conflictSet Finset.univ (fun i=>x i.val) a)
      (∀x:Fin r→Ambient n×ℝ,(R.segmentFamily (L:=L) Finset.univ (fun i=>x i.val)).card≤
        (physicalSegmentCountPoly n s 1).eval E*(1+r)^2)∧
      (∫⁻z:(Fin r→Ambient n×ℝ)×(Fin r→Ambient n×ℝ),∑a∈R.segmentFamily (L:=L) Finset.univ (fun i=>z.1 i.val),
        (R.newSegmentCount z.1 z.2 a:ℝ≥0∞)*p z.1 a^(4/3:ℝ)∂ν.prod ν)≤
        ((physicalSegmentCountPoly n s 3).eval E:ℕ)*((physicalSegmentCountPoly n s 1).eval E:ℕ)*C*(r:ℝ≥0∞)^(2/3:ℝ):=by
  obtain ⟨C,hC,H⟩:=actual_conflict_lemma81_separate_changes (4/3:ℝ) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro E L r P hy f hf hr
  dsimp only
  let R:=actualPhysicalRootMarks P.a P.c P.D P.hac
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  have hOld:∀H:Finset (Fin r),∀x:H→Ambient n×ℝ,R.heightChangeBudget H x L ((physicalMarkChangeBudgetPoly n s).eval E):=
    fun H x=>actual_physical_height_change_budget P H x hy
  have hFull:∀x:Fin r→Ambient n×ℝ,∀y:Fin r→Ambient n×ℝ,R.heightChangeBudget
      (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=>fullMarkSample x y i.val) L ((physicalMarkChangeBudgetPoly n s).eval E):=
    fun x y=>actual_physical_height_change_budget P Finset.univ _ hy
  have hM:= (H R μ hr hOld hFull).2
  refine ⟨?_,?_⟩
  · intro x
    have hD:=R.priorityFamily.actual_count (Finset.univ:Finset (Fin r)) (fun i=>x i.val)
      (R.changeBudget_of_height Finset.univ _ (hOld Finset.univ _))
    rw [physicalSegmentCountPoly_eval,one_mul]
    apply hD.trans
    rw [Finset.card_univ,Fintype.card_fin]
    exact conflictSegmentCountBound_quadratic _ _ _
  · rw [physicalSegmentCountPoly_eval,physicalSegmentCountPoly_eval,one_mul]
    convert hM using 2 <;> ring

end
end R604
