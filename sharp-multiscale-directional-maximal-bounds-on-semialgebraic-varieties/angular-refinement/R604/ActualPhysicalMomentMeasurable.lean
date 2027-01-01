module
public import R604.ActualPhysicalConflictMoment
public import R604.ActualConflictSecondMoment

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- The literal second conflict moment is measurable before selecting
any grouping witnesses. It is a finite sum over old names whose
presence, new counts and conflict probabilities are all Borel. -/
theorem finiteMarkFamily_secondMoment_measurable {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{r B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})(b:ℝ):
    Measurable (fun z:(β→Ω)×(Fin r→Ω)=>∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>z.1 i.val),
      (D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*(μ (D.conflictSet (Finset.univ:Finset β) (fun i=>z.1 i.val) c))^b):=by
  let p:=fun (x:β→Ω) (c:MarkSegmentName β L B)=>μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c)
  let G:=fun x:β→Ω=>D.segmentFamily (L:=L) (Finset.univ:Finset β) (fun i=>x i.val)
  let F:=fun z:(β→Ω)×(Fin r→Ω)=>∑c∈G z.1,(D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b
  change Measurable F
  have hG:Measurable (fun x:β→Ω=>fun i:(Finset.univ:Finset β)=>x i):=
    Measurable.of_eval (fun i=>measurable_pi_apply i.val)
  have hGM:∀c:MarkSegmentName β L B,MeasurableSet {x|c∈G x}:=(fun c=>
    (D.segmentFamily_measurable hEx hKey hLt hEq Finset.univ c).preimage hG)
  have hp:∀c:MarkSegmentName β L B,Measurable (fun x=>p x c):=fun c=>
    (D.conflictMass_measurable μ hEx hKey hLt Finset.univ c).comp hG
  have H:F=(fun z:(β→Ω)×(Fin r→Ω)=>∑c:MarkSegmentName β L B,if c∈G z.1 then
      (D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b else 0):=by
    funext z
    unfold F
    rw [←Finset.sum_filter]
    congr 1
    ext c
    simp
  rw [H]
  exact Finset.measurable_sum _ (fun c _=>((((measurable_of_countable (fun k:ℕ=>(k:ℝ≥0∞))).comp (D.newSegmentCount_measurable (r:=r) hEx hKey hLt hEq c))).mul
      (((hp c).comp measurable_fst).pow_const b)).piecewise ((hGM c).preimage measurable_fst) measurable_const)

end
end R604
