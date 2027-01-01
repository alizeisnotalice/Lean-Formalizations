module
public import R604.ActualAllowedRadiusMax
public import R604.ActualWallEndpointComparisonGraph

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

theorem curveComparison_good_larger_projection {n s m:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)
    (hac:a<c)(hm:∀i,(D i).b<m){u v t:ℝ}(huv:u<v)(ht:t∈Icc u v)
    (Γ:Set (Ambient n))(hΓ:MeasurableSet Γ)(hBad:curveBadSet D u v⊆Γ)
    (r:Fin s→ℝ)(f:AmbientL2 n):
    let A:=actualBoundedMultiplier (actualSmoothGroupSymbol (fun i=>chainExtended (D i) 0 t) r)
    let L:=actualBoundedMultiplier (curveComparisonSymbol (m:=m) D u v t r)
    A f=L f+A (actualFrequencyProjection n Γ hΓ f)-L (actualFrequencyProjection n Γ hΓ f):=by
  have h:=actualAlternative_good_projection (curveComparisonI s m) (curveComparisonJ s m)
    1 le_rfl (curveComparisonVectors D u v) (curveComparisonCoeffs D u v t r)
    (fun i=>chainExtended (D i) 0 t) r Γ hΓ
    (curveComparison_part s m) (curveComparison_expansion D hac hm u v t r)
  apply h
  filter_upwards [] with ξ
  intro hGood
  obtain ⟨σ,hσ⟩:=curveComparison_good D hac hm huv ht r ξ (fun h=>hGood (hBad h))
  exact ⟨σ,fun j hj=>by simpa using hσ j hj⟩

/-- Lift literal each-radius L² identities to a single AE equality for
every continuous representative at every real radius simultaneously. -/
theorem actual_continuous_radius_identity {n s:ℕ}
    (A B C D:(Fin s→ℝ)→AmbientL2 n)
    (a b c d:(Fin s→ℝ)→Ambient n→ℂ)
    (hA:∀r,(A r:Ambient n→ℂ)=ᵐ[volume]a r)
    (hB:∀r,(B r:Ambient n→ℂ)=ᵐ[volume]b r)
    (hC:∀r,(C r:Ambient n→ℂ)=ᵐ[volume]c r)
    (hD:∀r,(D r:Ambient n→ℂ)=ᵐ[volume]d r)
    (ha:∀ᵐx:Ambient n∂volume,Continuous (fun r=>a r x))
    (hb:∀ᵐx:Ambient n∂volume,Continuous (fun r=>b r x))
    (hc:∀ᵐx:Ambient n∂volume,Continuous (fun r=>c r x))
    (hd:∀ᵐx:Ambient n∂volume,Continuous (fun r=>d r x))
    (h:∀r,A r=B r+C r-D r):
    ∀ᵐx:Ambient n∂volume,∀r:Fin s→ℝ,a r x=b r x+c r x-d r x:=by
  let Q:=fun r:Fin s→ℚ=>fun i=>(r i:ℝ)
  have hQ:DenseRange Q:=DenseRange.piMap (fun _=>Rat.denseRange_cast)
  have hAE:∀ᵐx:Ambient n∂volume,∀q:Fin s→ℚ,a (Q q) x=b (Q q) x+c (Q q) x-d (Q q) x:=by
    rw [ae_all_iff]
    intro q
    let r:=Q q
    have H:∀ᵐx:Ambient n∂volume,A r x=B r x+C r x-D r x:=by
      rw [h]
      filter_upwards [Lp.coeFn_sub (B r+C r) (D r),Lp.coeFn_add (B r) (C r)] with x hx hy
      simpa only [Pi.sub_apply,Pi.add_apply] using hx.trans (congrArg (fun v=>v-D r x) (by simpa using hy))
    filter_upwards [H,hA r,hB r,hC r,hD r] with x H h1 h2 h3 h4
    rw [←h1,←h2,←h3,←h4,H]
  filter_upwards [ha,hb,hc,hd,hAE] with x h1 h2 h3 h4 h5
  have H:=hQ.equalizer h1 ((h2.add h3).sub h4) (by funext q;exact h5 q)
  exact congrFun H

theorem actual_continuous_radius_majorant {n s:ℕ}
    (A:(Fin s→ℝ)→AmbientL2 n)(R:(Fin s→ℝ)→Ambient n→ℂ)
    (hR:∀r,(A r:Ambient n→ℂ)=ᵐ[volume]R r)
    (hC:∀ᵐx:Ambient n∂volume,Continuous (fun r=>R r x))
    (G:Ambient n→ℝ≥0∞)(hG:∀r,∀ᵐx:Ambient n∂volume,ENNReal.ofReal ‖A r x‖≤G x):
    ∀ᵐx:Ambient n∂volume,∀r,ENNReal.ofReal ‖R r x‖≤G x:=by
  let Q:=fun q:Fin s→ℚ=>fun i=>(q i:ℝ)
  have hQ:DenseRange Q:=DenseRange.piMap (fun _=>Rat.denseRange_cast)
  have hAE:∀ᵐx:Ambient n∂volume,∀q:Fin s→ℚ,ENNReal.ofReal ‖R (Q q) x‖≤G x:=by
    rw [ae_all_iff]
    intro q
    filter_upwards [hR (Q q),hG (Q q)] with x h1 h2
    rwa [h1] at h2
  filter_upwards [hC,hAE] with x hCont hAll
  intro r
  exact hQ.induction_on (p:=fun r=>ENNReal.ofReal ‖R r x‖≤G x) r
    (isClosed_le (ENNReal.continuous_ofReal.comp hCont.norm) continuous_const) hAll

end
end R604
