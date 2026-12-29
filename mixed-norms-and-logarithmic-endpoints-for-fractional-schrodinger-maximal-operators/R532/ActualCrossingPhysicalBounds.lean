module
public import R532.ActualCrossingPhysicalOperatorFamily

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

structure ActualCrossingPhysicalBounds (α b:ℝ)(χ:ℝ→ℂ)
    (hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}) where
  c:ℝ
  C:ℝ
  M:ℝ
  J:ℝ
  hc:0<c
  hC:0<C
  hM:0≤M
  hJ:0≤J
  ker : ∀N>0,∀T:ℝ→ℝ,∀E:Set ℝ,∀x y,x≠y→
      ‖actualCrossingRestrictedTTstar α N χ T E x y‖≤
        M*actualQuadraticEnvelope T (N^(1-α)) c C N 1 x y
  adj : ∀(N:ℝ)(hN:1≤N),∀(T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→
    ∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B),
    ∀s:ℝ,ActualEndpointAdjointBound
      ((N^(-s):ℝ)•(actualCrossingPhysicalData (zero_lt_one.trans_le hN) α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB).physicalOperator)
       N s (actualCrossingOrder α b) (actualCrossingDual b) (actualCrossingV b) J

theorem actualCrossingPhysicalBounds_exists {α b:ℝ}(hα:0<α)(hα1:α<1)(hb:2<b)(hb3:b<3)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    Nonempty (ActualCrossingPhysicalBounds α b χ hχ hs):=by
  obtain ⟨c,C,M,hc,hC,hM,Hker⟩:=actualCrossingRestrictedTTstar_bound hα hα1 χ hχ hs
  obtain ⟨J,hJ,Hmass⟩:=actualCrossingPhysical_adjoint_mass hα hα1 hb.le hb3 (q:=2*b/(b-1)) rfl
    (actualCrossingDual_hc (by linarith:1<b)) χ hχ hs
  refine ⟨⟨c,C,M,J,hc,hC,hM,hJ,Hker,?_⟩⟩
  intro N hN T hT ht E hE hEV B hB hχB s
  rw [actualCrossingOrder_annulus (α:=α) hb,actualCrossingV_annulus hb]
  exact Hmass N hN T hT ht E hE hEV B hB hχB s

namespace ActualCrossingPhysicalBounds
variable {α b:ℝ}{χ:ℝ→ℂ}{hχ:ContDiff ℝ ∞ χ}{hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}}

def family (P:ActualCrossingPhysicalBounds α b χ hχ hs){x:ℝ}(hα1:α<1)(hx:2<x)(hxb:x<b)
    (T:ℝ→ℝ)(hT:Measurable T)(ht:∀z,|T z|≤1)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B):ActualTimeFamily:=by
  let A:=actualCrossingPhysicalOperatorFamily α T hT χ hχ.continuous.measurable hs E hE hEV B hB hχB
  let K:=fun j:ℕ=>actualCrossingRestrictedTTstar α ((2:ℝ)^j) χ T E
  have hKer:∀j z w,z≠w→‖K j z w‖≤P.M*actualQuadraticEnvelope T (((2:ℝ)^j)^(1-α)) P.c P.C ((2:ℝ)^j) 1 z w:=
    fun j z w hzw=>P.ker _ (by positivity) T E z w hzw
  have hRep:∀j:ℕ,ActualTTstarRepresentation (((2:ℝ)^(-(j:ℝ)*actualCrossingOrder α x):ℝ)•A j)
      ((2:ℝ)^j) (actualCrossingOrder α x) (1/4) (K j):=by
    intro j
    rw [actualCrossing_dyadic_scaling]
    exact actualCrossingPhysical_TTstar (N:=(2:ℝ)^j) (by positivity) α T hT χ hχ.continuous.measurable hs
      E hE hEV B hB hχB (actualCrossingOrder α x)
  have hEnd:∀j:ℕ,ActualEndpointAdjointBound (((2:ℝ)^(-(j:ℝ)*actualCrossingOrder α x):ℝ)•A j)
      ((2:ℝ)^j) (actualCrossingOrder α x) (actualCrossingOrder α b) (actualCrossingDual b) (actualCrossingV b) P.J:=by
    intro j
    rw [actualCrossing_dyadic_scaling]
    exact P.adj ((2:ℝ)^j) (one_le_pow₀ (by norm_num)) T hT ht E hE hEV B hB hχB (actualCrossingOrder α x)
  exact actualCrossingMakeFamily hα1 hx hxb A K T hT P.hc P.hC P.hM P.hJ hKer hRep hEnd

def weakConstant (P:ActualCrossingPhysicalBounds α b χ hχ hs)(x:ℝ):ℝ≥0∞:=
  let θ:=actualCrossingTheta x b
  let p:=actualCrossingDual x
  let v:=θ*3/4+(1-θ)*actualCrossingV b
  let e:=θ/4
  let Ck:=max 1 ((Real.sqrt (P.M*(9+actualRemainderConstant 1)))^θ*P.J^(1-θ))
  let Cd:=6/e+1+actualDeletionBudget P.c P.C ((2:ℝ)^(1-α))*(1+3*Real.log 2/e)^2/(1/4:ℝ)^v⁻¹
  let S:=∑'k:ℕ,Cd*((k:ℝ)+1)^2*((1/2:ℝ)^(p-v⁻¹))^k
  ENNReal.ofReal ((Ck^p*S)^p⁻¹)

theorem family_constant (P:ActualCrossingPhysicalBounds α b χ hχ hs){x:ℝ}(hα1:α<1)(hx:2<x)(hxb:x<b)
    (T:ℝ→ℝ)(hT:Measurable T)(ht:∀z,|T z|≤1)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B):
    let F:=P.family hα1 hx hxb T hT ht E hE hEV B hB hχB
    ENNReal.ofReal (F.adjointSumConstant^F.p⁻¹)=P.weakConstant x:=by
  rfl

end ActualCrossingPhysicalBounds
end
end R532
