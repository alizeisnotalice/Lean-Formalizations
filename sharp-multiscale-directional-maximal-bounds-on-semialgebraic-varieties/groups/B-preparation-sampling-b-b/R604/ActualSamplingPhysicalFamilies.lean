module
public import R604.ActualSamplingNormExpectation

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped Classical ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def markerIdentityExpansion {n s:ℕ}(v:Fin s→Ambient (n+1)){B:ℝ}(hB:1≤B)(bad:Set (Ambient (n+1))):
    MarkerComparisonExpansion (n+1) s (n+1) v B bad where
  U i j:=if j=0 then v i else 0
  A i j:=if j=0 then 1 else 0
  expansion:=by intro i;simp [Finset.sum_ite_eq',ite_smul]
  good:=by
    intro ξ hξ i j
    by_cases h:j=0
    · simp [h]
      exact le_mul_of_one_le_left (abs_nonneg _) hB
    · simp [h,mul_nonneg (show 0≤B by linarith) (abs_nonneg _)]

/-- A complete actual comparison family for each independent
spectral sample, from the literal joint semialgebraic chain columns
and true nearest physical marker. Null exceptional samples use
the identity, not an assumed estimate. -/
theorem actual_sampling_physical_families (m n s:ℕ)(Q:ℕ[X]):
    ∃C:ℝ,0<C∧∃M:ℕ,∀{E r:ℕ}{α:Type*}[Finite α]
      (V:Fin s→Set (Ambient m))(S:Fin s→Ambient m→Set ℝ)
      (X:Fin s→ℕ→Ambient m→ℝ→Ambient (n+1))(A:Fin s→ℕ→SAExpr ((m+1)+(n+1)))
      (hAS:∀i j,(A i j).size≤E)(hAD:∀i j,(A i j).degree≤E)
      (hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient (n+1),
        (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t)
      (y:α→Ambient m)(hy:∀z i,y z∈V i)
      (a c t:α→ℝ)(D:∀z,Fin s→FiberChainData (n+1) (a z) (c z))
      (hac:∀z,a z<c z)(ht:∀z,t z∈Ioo (a z) (c z))
      (hDom:∀z i,Ioo (a z) (c z)⊆S i (y z))
      (hX:∀z i j,j≤(D z i).b→∀u∈Ioo (a z) (c z),X i j (y z) u=(D z i).X j u)
      {K:ℝ}(hK:1≤K)(hQ:K≤((Q.eval E:ℕ):ℝ))(dw:α→Fin s→ℕ→ℝ→ℝ)
      (hwDer:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),HasDerivAt ((D z i).w j) (dw z i j u) u)
      (hRel:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),|dw z i j u/(D z i).w j u|≤K/markerDistance (a z) (c z) u)
      (f:AmbientL2 (n+1))(hf:f≠0),
      ∃F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s (s*(n+1)) 1 α
        (fun z i=>chainExtended (D z i) 0 (t z)),
        (∀R,(F R).B=physicalMarkerBudget C M E)∧
        (∀R z,(F R).bad z=actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R))∧
        ∀ᵐR∂Measure.pi (fun _=>actualSpectralProbability f),∀z,
          ∃e∈actualSampleMarkerSet (D z) R,0< |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
            |e-t z|≤markerDistance (a z) (c z) (t z)∧
            ∀ξ∉(F R).bad z,∀i:Fin s,
              markerMonotone (D z i) (t z) e ξ:=by
  obtain ⟨C,hC,M,H⟩:=actual_physical_marker_comparison m (n+1) s Q
  refine ⟨C,hC,M,?_⟩
  intro E r α _ V S X A hAS hAD hA y hy a c t D hac ht hDom hX K hK hQ dw hwDer hRel f hf
  let B:=physicalMarkerBudget C M E
  have hB:1≤B:=physicalMarkerBudget_ge_one C M E
  let v:=fun z i=>chainExtended (D z i) 0 (t z)
  let bad:=fun (R:Fin r→Ambient (n+1)) z=>actualFiberMarkBad (D z) (t z) (actualSampleRadius (D z) (t z) R)
  have hBad:∀R z,MeasurableSet (bad R z):=fun R z=>actualFiberMarkBad_measurable (D z) (hac z) _ _
  have hAE:∀ᵐR:Fin r→Ambient (n+1)∂Measure.pi (fun _=>actualSpectralProbability f),∀z:α,
      ∃e∈actualSampleMarkerSet (D z) R,0< |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
        |e-t z|≤markerDistance (a z) (c z) (t z)∧
        ∀u∈actualSampleMarkerSet (D z) R,|e-t z|≤|u-t z|:=
    ae_all_iff.mpr (fun z=>actualSample_nearest_ae (D z) (hac z) (ht z) f hf)
  have hAvail:∀R:Fin r→Ambient (n+1),∀z:α,Nonempty (MarkerComparisonExpansion (n+1) s (n+1) (v z) B (bad R z)):=by
    intro R z
    by_cases hGood:∃e∈Icc (a z) (c z),0< |e-t z|∧ |e-t z|=actualSampleRadius (D z) (t z) R∧
      |e-t z|≤markerDistance (a z) (c z) (t z)
    · obtain ⟨e,he,hρ,heq,hDist⟩:=hGood
      obtain ⟨U⟩:=H V S X A hAS hAD hA (y z) (hy z) (D z) (hac z) (hDom z) (hX z)
        hK hQ (dw z) (hwDer z) (hRel z) (t z) (ht z) e he hρ hDist
      rw [heq] at U
      exact ⟨U⟩
    · exact ⟨markerIdentityExpansion (v z) hB (bad R z)⟩
  let F:=fun R=>actualMarkerComparisonFamily hB (bad R) (hBad R)
    (fun z=>Classical.choice (hAvail R z))
  refine ⟨F,fun R=>rfl,fun R z=>rfl,?_⟩
  filter_upwards [hAE] with R hR z
  obtain ⟨e,he,hρ,heq,hDist,hNearest⟩:=hR z
  refine ⟨e,he,hρ,heq,hDist,?_⟩
  intro ξ hξ i
  have hBad:ξ∉actualFiberMarkBad (D z) (t z) |e-t z|:=by rw [heq];exact hξ
  exact actual_sampling_good_monotone (D z) (hac z) (ht z) hρ hDist ξ hBad i

end
end R604
