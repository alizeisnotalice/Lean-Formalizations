module
public import R604.ActualSamplingFullNormExact
public import R604.ActualSmoothAllRadii

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 3000000

/-- Original Proposition 7.1, including the full independent positive
real-radius smooth maximal function in a continuous AE representative,
the true finite lower-dimensional group comparison norm, common input
spectral probability and strict N/(r+1) error. All coefficient and
complexity budgets are fixed before arbitrary E, r, labels and f. -/
theorem actual_proposition_7_1_full_exact {m n s:ℕ}(b:Fin s→ℕ)(Q:ℕ[X]):
    ∃M:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀{E r:ℕ}{α:Type*}[Finite α]
      (P:SamplingPreparedCell m (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (f:AmbientL2 (n+1))(hf:f≠0),
      letI:=Fintype.ofFinite α
      ∃A:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z u,(actualBoundedMultiplier (actualSmoothGroupSymbol (P.original z) u) f:Ambient (n+1)→ℂ)=ᵐ[volume] A z u)∧
      (∀ᵐx:Ambient (n+1)∂volume,∀z,Continuous (fun u=>A z u x))∧
      ∃F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s (s*(n+1)) 1 α P.original,
      ∃g:(Fin r→Ambient (n+1))→α→SamplingGroupLabel m (n+1) s,
        (∀R,(F R).B=samplingAnalyticBudget m (n+1) s b Q E)∧
        (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        (∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),
          (Finset.univ.image (g R)).card≤(samplingGroupCountPoly m (n+1) s b).eval E*(r+1)∧
          ∀B∈Finset.univ.image (g R),∃S:Set (Ambient m),∃W:Ambient m→Fin (s*(n+1))→Ambient (n+1),
            GroupCarrier ((samplingGroupComplexityPoly m (n+1) s b).eval E) m S W∧
            (↑((comparisonGroup (g R) Finset.univ B).image P.y):Set (Ambient m))⊆S∧
            groupMaximal (comparisonGroup (g R) Finset.univ B) (F R).w=
              groupMaximal ((comparisonGroup (g R) Finset.univ B).image P.y) W)∧
        (∫⁻x,(⨆z:α,⨆u:Fin s→ℝ,⨆(_:∀i,0<u i),ENNReal.ofReal ‖A z u x‖)^2∂volume)/ENNReal.ofReal ‖f‖^2≤
          C*((E+1:ℕ):ℝ≥0∞)^M*(
          (∫⁻ R:Fin r→Ambient (n+1),∑a∈Finset.univ.image (g R),
            (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) Finset.univ a) (F R).w))^2
            ∂Measure.pi (fun _=>actualSpectralProbability f))+
          (Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹):=by
  obtain ⟨M,C,hC,H⟩:=actual_sampling_full_norm_exact (m:=m) (n:=n) (s:=s) b Q
  refine ⟨M,C,hC,?_⟩
  intro E r α _ P hb hQ f hf
  letI:=Fintype.ofFinite α
  obtain ⟨F,g,hFB,hBad,hGeo,hNorm⟩:=H (r:=r) P hb hQ f hf
  obtain ⟨A,hA,hAr⟩:=actual_smooth_all_real_radii (Finset.univ:Finset α) P.original f
  refine ⟨A,hA,hAr.mono (fun x hx z=>hx.1 z (Finset.mem_univ z)),F,g,hFB,hBad,hGeo,?_⟩
  have hEq:(∫⁻x,(⨆z:α,⨆u:Fin s→ℝ,⨆(_:∀i,0<u i),ENNReal.ofReal ‖A z u x‖)^2∂volume)=
      ∫⁻x,(smoothGroupMaxRat Finset.univ P.original f x)^2∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hAr] with x hx
    congr 1
    simpa only [Finset.mem_univ,iSup_pos] using hx.2
  rwa [hEq]

end
end R604
