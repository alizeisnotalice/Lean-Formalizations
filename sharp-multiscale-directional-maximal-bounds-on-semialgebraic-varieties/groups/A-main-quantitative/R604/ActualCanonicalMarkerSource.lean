module
public import R604.ActualSamplingNamedGeometry
public import R604.ActualSamplingPhysicalFamilies

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

abbrev PreparedMarkerExpansion {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(z:α)(e:ℝ):=
  MarkerComparisonExpansion n s n (P.original z) (samplingAnalyticBudget m n s P.b Q E)
    (actualFiberMarkBad (P.D z) (P.t z) |e-P.t z|)

def nearPreparedVectors {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)(z:α)(e:ℝ):Fin s→Fin n→Ambient n:=
  fun i=>markerPaddedVector (fun k:Fin (P.b i+1)=>P.X i k.val (P.y z) e)

/-- One source of exact marker expansions chosen before all independent
sample sizes. The same original label and marker height produce one
literal expansion and coefficients, so adjacent dyadic telescopes
cannot silently use different comparisons at a shared level. -/
structure PreparedCanonicalMarkerSource {m n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X]) where
  Lfar:∀i:Fin s,Finset (SAExpr (FarWitnessDim m n (P.b i)))
  hFar:∀i,(Lfar i).card≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧
    ∀B∈Lfar i,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n (P.b i))) B∧
      B.size≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E∧B.degree≤(cadFarMarkerJointBudgetPoly m n (P.b i)).eval E
  Near:∀z e,0< |e-P.t z|→ |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)→
    {Ex:PreparedMarkerExpansion P Q z e // Ex.U=nearPreparedVectors P z e}
  Far:∀z e,markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K)< |e-P.t z|→
    0< |e-P.t z|→ |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)→
    Σ G:(∀i:Fin s,↥(Lfar i)),Σ w:(∀i:Fin s,FarWitnessSlots n (P.b i)→ℝ),
      {Ex:PreparedMarkerExpansion P Q z e //
        (∀i,(G i).val.holds (concatAmbient (cadTuplePoint (P.y z) ![P.a z,P.c z]) (namedPoint (w i))))∧
        Ex.U=(fun i=>markerPaddedVector (farBasisRead (w i) (Fin.last (P.b i))))}

def preparedCanonicalMarkerSource {m n s E:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ)):
    PreparedCanonicalMarkerSource P Q:=by
  let F:=Classical.choose (actual_prepared_far_branches P Q hQ)
  have hF:=(Classical.choose_spec (actual_prepared_far_branches P Q hQ))
  refine ⟨F,hF.1,?_,?_⟩
  · intro z e hρ hNear
    let H:=actual_prepared_near_branch P Q z e hρ hNear
    let q:=Classical.choose H
    have hq:=Classical.choose_spec H
    exact ⟨⟨nearPreparedVectors P z e,q,hq.1,hq.2⟩,rfl⟩
  · intro z e hfar hρ hDist
    let H:=hF.2 z e hfar hρ hDist
    let G:=Classical.choose H
    have hG:=Classical.choose_spec H
    let w:=Classical.choose hG
    have hw:=Classical.choose_spec hG
    let q:=Classical.choose hw
    have hq:=Classical.choose_spec hw
    exact ⟨G,w,⟨⟨fun i=>markerPaddedVector (farBasisRead (w i) (Fin.last (P.b i))),q,hq.2.1,hq.2.2⟩,hq.1,rfl⟩⟩

def PreparedCanonicalMarkerSource.expand {m n s E:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (z:α)(e:ℝ)(hρ:0< |e-P.t z|)(hDist:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    PreparedMarkerExpansion P Q z e:=
  if hNear:|e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)/(20*P.K) then
    (src.Near z e hρ hNear).val
  else (src.Far z e (lt_of_not_ge hNear) hρ hDist).2.2.val

def PreparedCanonicalMarkerSource.family {m n s E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (R:Fin r→Ambient n)(e:α→ℝ)
    (hρ:∀z,0< |e z-P.t z|)(hEq:∀z,|e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ActualComparisonFamily n s (s*n) 1 α P.original:=
  actualMarkerComparisonFamily (samplingAnalyticBudget_ge_one m n s E P.b Q)
    (fun z=>actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
    (fun z=>actualFiberMarkBad_measurable (P.D z) (P.hac z) _ _)
    (fun z=>
      let Ex:=src.expand z (e z) (hρ z) (hDist z)
      ⟨Ex.U,Ex.A,Ex.expansion,fun ξ hξ i j=>Ex.good ξ (by rw [hEq z];exact hξ) i j⟩)

theorem canonical_family_same_heights {m n s E r:ℕ}{α:Type*}
    {P:SamplingPreparedCell m n s E α}{Q:ℕ[X]}(src:PreparedCanonicalMarkerSource P Q)
    (R:Fin r→Ambient n)(e e':α→ℝ)(he:e=e')
    (hρ:∀z,0< |e z-P.t z|)(hEq:∀z,|e z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist:∀z,|e z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z))
    (hρ':∀z,0< |e' z-P.t z|)(hEq':∀z,|e' z-P.t z|=actualSampleRadius (P.D z) (P.t z) R)
    (hDist':∀z,|e' z-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    src.family R e hρ hEq hDist=src.family R e' hρ' hEq' hDist':=by subst e';rfl

end
end R604
