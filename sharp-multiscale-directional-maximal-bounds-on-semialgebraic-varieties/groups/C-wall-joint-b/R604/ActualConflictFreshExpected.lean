module
public import R604.ActualConflictFreshMeasurable

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section

theorem FiniteMarkFamily.fresh_no_tie_ae {β Ω κ:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    {r B L:ℕ}(D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hAtom:∀j m k,μ {z|D.key z j m=k}=0)(x:β→Ω)(c:MarkSegmentName β L B):
    ∀ᵐy:Fin r→Ω∂Measure.pi (fun _=>μ),∀j∈Finset.Icc c.1.val c.2.1.val,∀i:Fin r,∀m:Fin B,
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.1∧
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.2:=by
  have H:∀ᵐy:Fin r→Ω∂Measure.pi (fun _=>μ),∀j:ℕ,∀i:Fin r,∀m:Fin B,
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.1∧
      D.key (y i) j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.2:=by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro m
    have h1:∀ᵐz∂μ,D.key z j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.1:=by
      apply ae_iff.mpr
      simpa using hAtom j m _
    have h2:∀ᵐz∂μ,D.key z j m≠D.sampleKey (Finset.univ:Finset β) (fun i=>x i.val) j c.2.2.2:=by
      apply ae_iff.mpr
      simpa using hAtom j m _
    exact (measurePreserving_eval (fun _:Fin r=>μ) i).quasiMeasurePreserving.ae (h1.and h2)
  exact H.mono (fun _ h j _=>h j)

theorem conflictSegmentCountBound_quadratic (B P K:ℕ):
    conflictSegmentCountBound B P K≤conflictSegmentCountBound B P 1*(1+K)^2:=by
  unfold conflictSegmentCountBound
  have h:2+K*B≤(2+B)*(1+K):=by nlinarith
  have H:1+K≤(1+K)^2:=by nlinarith
  have h2:2+K*B≤(2+B)*(1+K)^2:=(h.trans (Nat.mul_le_mul_left _ H))
  calc
    _≤(2+B)*(1+K)^2+3*((2+B)*(1+K)^2)*P+4*((2+B)*(1+K))^2*P:=by gcongr
    _=_:=by ring

theorem actual_conflict_binomial_weight_ae {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ]{r:ℕ}(S:Set Ω)(hS:MeasurableSet S)
    (b:ℝ)(hb:0<b)(A:ℝ≥0∞)(hA:A≠⊤)(J:(Fin r→Ω)→ℝ≥0∞)
    (hJ:∀ᵐR:Fin r→Ω∂Measure.pi (fun _=>μ),J R≤A*(1+(conflictCount S R:ℝ≥0∞))^2):
    (∫⁻R:Fin r→Ω,J R*(μ S)^b∂Measure.pi (fun _=>μ))≤
      A*((μ S)^b+3*(r:ℝ≥0∞)*(μ S)^(b+1)+(r:ℝ≥0∞)^2*(μ S)^(b+2)):=by
  let J':=(fun R=>min (J R) (A*(1+(conflictCount S R:ℝ≥0∞))^2))
  have hEq:(fun R:Fin r→Ω=>J R*(μ S)^b)=ᵐ[Measure.pi (fun _=>μ)](fun R=>J' R*(μ S)^b):=
    hJ.mono (fun R h=>by simp [J',min_eq_left h])
  rw [lintegral_congr_ae hEq]
  exact actual_conflict_binomial_weight μ S hS b hb A hA J' (fun R=>min_le_right _ _)

theorem FiniteMarkFamily.newSegmentCount_expected {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]
    [MeasurableSpace Ω][MeasurableSpace κ]{r B L P:ℕ}
    (D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
    (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
    (hLt:MeasurableSet {p:κ×κ|p.1<p.2})
    (hAtom:∀j m k,μ {z|D.key z j m=k}=0)
    (x:β→Ω)(c:MarkSegmentName β L B)(hc:c∈D.segmentFamily Finset.univ (fun i=>x i))
    (hBud:∀y:Fin r→Ω,D.ChangeBudget (Finset.univ:Finset (β⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P)
    (b:ℝ)(hb:0<b):
    let p:=μ (D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c)
    (∫⁻y:Fin r→Ω,(D.newSegmentCount x y c:ℝ≥0∞)*p^b∂Measure.pi (fun _=>μ))≤
      (conflictSegmentCountBound B (3*P) 1:ℝ≥0∞)*(p^b+3*(r:ℝ≥0∞)*p^(b+1)+(r:ℝ≥0∞)^2*p^(b+2)):=by
  dsimp
  let S:=D.conflictSet (Finset.univ:Finset β) (fun i=>x i.val) c
  have hS:MeasurableSet S:=(D.conflictSet_measurable hEx hKey hLt Finset.univ c).preimage
    (measurable_const.prodMk measurable_id)
  apply actual_conflict_binomial_weight_ae μ S hS b hb _ (by finiteness)
  filter_upwards [D.fresh_no_tie_ae (r:=r) μ hAtom x c] with y hy
  have H:=D.newSegmentCount_bound x y c hc (hBud y) hy
  have H':D.newSegmentCount x y c≤conflictSegmentCountBound B (3*P) 1*(1+conflictCount S y)^2:=
    H.trans (conflictSegmentCountBound_quadratic B (3*P) _)
  exact_mod_cast H'

end
end R604
