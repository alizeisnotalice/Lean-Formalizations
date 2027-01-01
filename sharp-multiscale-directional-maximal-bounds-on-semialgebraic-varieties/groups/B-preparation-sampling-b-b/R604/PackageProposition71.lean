module
public import R604.ActualProposition71Exact
@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
theorem paper_proposition_7_1_polynomial {m n s:ℕ}(b:Fin s→ℕ)(Q:ℕ[X]):
    ∃M:ℕ,∃C:ℝ≥0∞,∃C0:ℝ,∃pB pCount pComp:ℕ[X],C≠⊤∧1≤C0∧(∀E,1≤pB.eval E)∧∀{E r:ℕ}{α:Type*}[Finite α]
      (P:SamplingPreparedCell m (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (f:AmbientL2 (n+1))(hf:f≠0),
      letI:=Fintype.ofFinite α
      ∃A:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z u,(actualBoundedMultiplier (actualSmoothGroupSymbol (P.original z) u) f:Ambient (n+1)→ℂ)=ᵐ[volume] A z u)∧
      (∀ᵐx:Ambient (n+1)∂volume,∀z,Continuous (fun u=>A z u x))∧
      ∃F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s (s*(n+1)) 1 α P.original,
      ∃g:(Fin r→Ambient (n+1))→α→SamplingGroupLabel m (n+1) s,
        (∀R,(F R).B=C0*(pB.eval E:ℕ))∧
        (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        (∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),
          (Finset.univ.image (g R)).card≤pCount.eval E*(r+1)∧
          ∀B∈Finset.univ.image (g R),∃S:Set (Ambient m),∃W:Ambient m→Fin (s*(n+1))→Ambient (n+1),
            GroupCarrier (pComp.eval E) m S W∧
            (↑((comparisonGroup (g R) Finset.univ B).image P.y):Set (Ambient m))⊆S∧
            groupMaximal (comparisonGroup (g R) Finset.univ B) (F R).w=
              groupMaximal ((comparisonGroup (g R) Finset.univ B).image P.y) W)∧
        (∫⁻x,(⨆z:α,⨆u:Fin s→ℝ,⨆(_:∀i,0<u i),ENNReal.ofReal ‖A z u x‖)^2∂volume)/ENNReal.ofReal ‖f‖^2≤
          C*((E+1:ℕ):ℝ≥0∞)^M*(
          (∫⁻ R:Fin r→Ambient (n+1),∑a∈Finset.univ.image (g R),
            (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) Finset.univ a) (F R).w))^2
            ∂Measure.pi (fun _=>actualSpectralProbability f))+
          (Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹):=by
  obtain ⟨M,C,hC,H⟩:=actual_proposition_7_1_full_exact (m:=m) (n:=n) (s:=s) b Q
  refine ⟨M,C,samplingAnalyticConstant m (n+1) s b,samplingAnalyticPoly m (n+1) s b Q,
    samplingGroupCountPoly m (n+1) s b,samplingGroupComplexityPoly m (n+1) s b,hC,
    samplingAnalyticConstant_ge_one m (n+1) s b,fun E=>samplingAnalyticPoly_ge_one m (n+1) s E b Q,?_⟩
  intro E r α _ P hb hQ f hf
  exact H P hb hQ f hf

end
end R604
