module
public import R604.HelperJointPsiAlternativeSum
public import R604.HelperSignMarkerTransport
public import R604.ActualCurveLocalMaxBound

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def augmentedCurveSmooth {n s q:ℕ}{a c:ℝ}(D:Fin (s+q)→FiberChainData n a c):Fin s→FiberChainData n a c:=
  fun i=>D (Fin.castAdd q i)

def augmentedCurveSign {n s q:ℕ}{a c:ℝ}(D:Fin (s+q)→FiberChainData n a c):Fin q→FiberChainData n a c:=
  fun i=>D (Fin.natAdd s i)

theorem augmentedCurve_good_signs {n s q:ℕ}{a c:ℝ}(D:Fin (s+q)→FiberChainData n a c)(hac:a<c)
    {u v t:ℝ}(huv:u<v)(hU:u∈Icc a c)(hT:t∈Icc a c)(ht:t∈Icc u v):
    ∀ᵐξ:Ambient n∂volume,ξ∉curveBadSet D u v→∀i:Fin q,
      actualComplexSign ⟪ξ,curveDirections (augmentedCurveSign (s:=s) D) t i⟫_ℝ=
        actualComplexSign ⟪ξ,curveDirections (augmentedCurveSign (s:=s) D) u i⟫_ℝ:=by
  let U:=augmentedCurveSign (s:=s) D
  have hn:∀w∈Icc a c,∀i:Fin q,curveDirections U w i≠0:=fun w hw i=>
    actualChainExtended_nonzero_at (U i) hac 0 (Nat.zero_le _) hw
  have hE:∀w∈Icc a c,∀ᵐξ:Ambient n∂volume,∀i:Fin q,⟪ξ,curveDirections U w i⟫_ℝ≠0:=by
    intro w hw
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa only [not_not] using actual_hyperplane_null _ (hn w hw i)
  filter_upwards [hE u hU,hE t hT] with ξ hu htz hGood i
  have hF:Continuous (fun w=>⟪ξ,curveDirections U w i⟫_ℝ):=
    continuous_const.inner (chainExtended_continuous (U i) hac 0)
  have hz:∀w∈Ioo u v,⟪ξ,curveDirections U w i⟫_ℝ≠0:=by
    intro w hw hZ
    exact hGood (mem_iUnion.mpr ⟨Fin.natAdd s i,0,Nat.zero_le _,w,hw,hZ⟩)
  exact actualSign_closed_interval hF huv ht ⟨le_rfl,huv.le⟩ hz (htz i) (hu i)

theorem augmentedCurve_good_projection {n s q m:ℕ}{a c:ℝ}
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)(D:Fin (s+q)→FiberChainData n a c)
    (hac:a<c)(hm:∀i,(D i).b<m){u v t:ℝ}(huv:u<v)(hU:u∈Icc a c)(hT:t∈Icc a c)
    (ht:t∈Icc u v)(r:Fin s→ℝ)(f:AmbientL2 n):
    let Ds:=augmentedCurveSmooth (q:=q) D
    let Du:=augmentedCurveSign (s:=s) D
    let S:=curveBadSet D u v
    let hS:=curveBadSet_measurable D hac u v
    let A:=actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (curveDirections Ds t) (curveDirections Du t) r)
    let L:=actualBoundedMultiplier ((jointPsiAlternativeOp Ψ (curveComparisonI s m) (curveComparisonJ s m)
      1 le_rfl (curveComparisonVectors Ds u v) (curveComparisonCoeffs Ds u v t r)).mul
      (actualDirectionalSignProduct (curveDirections Du u)))
    A f=L f+A (actualFrequencyProjection n S hS f)-L (actualFrequencyProjection n S hS f):=by
  let Ds:=augmentedCurveSmooth (q:=q) D
  let Du:=augmentedCurveSign (s:=s) D
  have hms:∀i,(Ds i).b<m:=fun i=>hm _
  have hSign:=augmentedCurve_good_signs D hac huv hU hT ht
  apply augmentedPsiAlternative_good_projection Ψ hΨ (curveComparisonI s m) (curveComparisonJ s m)
    1 le_rfl (curveComparisonVectors Ds u v) (curveComparisonCoeffs Ds u v t r)
    (curveDirections Ds t) r (curveDirections Du t) (curveDirections Du u)
    (curveBadSet D u v) (curveBadSet_measurable D hac u v) (curveComparison_part s m)
    (curveComparison_expansion Ds hac hms u v t r) _ hSign
  filter_upwards [] with ξ hGood
  have hs:ξ∉curveBadSet Ds u v:=by
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    exact hGood (mem_iUnion.mpr ⟨Fin.castAdd q i,hi⟩)
  obtain ⟨σ,hσ⟩:=curveComparison_good Ds hac hms huv ht r ξ hs
  exact ⟨σ,fun j hj=>by simpa [curveDirections] using hσ j hj⟩

end
end R604
