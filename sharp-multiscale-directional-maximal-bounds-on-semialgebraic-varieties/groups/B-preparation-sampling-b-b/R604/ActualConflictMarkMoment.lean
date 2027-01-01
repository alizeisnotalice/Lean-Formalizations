module
public import R604.PublicPaperVocabulary
public import R604.ActualConflictMarkWitnessModel

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u v w

def FiniteMarkFamily.ChangeBudget {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {B:ℕ}(D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(L P:ℕ):Prop:=
    (∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈D.samplePresent H x j\D.samplePresent H x (j+1))).card≤P)∧
    (∀a∈markRoster B H,((Finset.range L).filter (fun j=>a∈D.samplePresent H x (j+1)\D.samplePresent H x j)).card≤P)∧
    (∀p∈(markRoster B H).product (markRoster B H),((Finset.range L).filter
      (fun j=>p∈invertedPairs (D.samplePresent H x j) (D.samplePresent H x (j+1))
        (markRank (D.sampleKey H x j)) (markRank (D.sampleKey H x (j+1))))).card≤P)

-- Source declaration relocated unchanged to PublicPaperVocabulary: conflictSegmentCountBound

theorem conflictSegmentCountBound_mono {B P:ℕ}{n m:ℕ}(h:n≤m):
    conflictSegmentCountBound B P n≤conflictSegmentCountBound B P m:=by
  unfold conflictSegmentCountBound
  gcongr

theorem FiniteMarkFamily.actual_count {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    {B L P:ℕ}(D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(h:D.ChangeBudget H x L P):
    (D.segmentFamily (L:=L) H x).card≤conflictSegmentCountBound B P H.card:=
  D.segmentFamily_count H x P h.1 h.2.1 h.2.2

/-- True physical indexed-mark conflict moment for every primitive
Borel mark family with the original finite column-change budget. -/
theorem actual_finite_mark_conflict_moment (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{β:Type u}{Ω:Type v}{κ:Type w}[Fintype β][DecidableEq β][MeasurableSpace Ω]
      [MeasurableSpace κ][LinearOrder κ] {B L P:ℕ}(D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
      (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
      (hR:16≤Fintype.card β)(hBudget:∀H:Finset β,∀x:H→Ω,D.ChangeBudget H x L P),
      (∫⁻x:β→Ω,∑c∈D.segmentFamily (L:=L) Finset.univ (fun i=>x i),(μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c))^b
        ∂Measure.pi (fun _=>μ))≤
          (conflictSegmentCountBound B P (Fintype.card β/2):ℝ≥0∞)*C*((Fintype.card β-Fintype.card β/2+1:ℕ):ℝ≥0∞)^(-b):=by
  obtain ⟨C,hC,H⟩:=actual_conflict_moment_bound.{u,v,u} b hb
  refine ⟨C,hC,?_⟩
  intro β Ω κ _ _ _ _ _ B L P D μ _ hEx hKey hLt hEq hR hBudget
  let E:=D.toConflictModel (β:=β) (L:=L) hEx hKey hLt hEq
  apply H E μ hR (conflictSegmentCountBound B P (Fintype.card β/2))
  intro H hH x
  have hh:H.card=Fintype.card β/2:=(Finset.mem_powersetCard.mp hH).2
  have h:=D.actual_count H x (hBudget H x)
  simpa [E,FiniteMarkFamily.toConflictModel,hh] using h

end
end R604
