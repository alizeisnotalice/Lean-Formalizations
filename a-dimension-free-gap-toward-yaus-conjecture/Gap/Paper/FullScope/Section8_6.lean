module
public import Gap.Recovery.ActualM22FixedUniformShapes
public import Gap.Recovery.ActualM22DynamicUniformShapes
public import Gap.Recovery.Section8.ActualM23FixedFromM22
public import Gap.Recovery.Section8.ActualM23FixedBeforeFromM22
public import Gap.Recovery.Section8.ActualM23DynamicFromM22
public import Gap.Recovery.Section8.ActualM23FixedSplitFromM22
public import Gap.Recovery.Section8.ActualM23FixedBeforeSplitFromM22
public import Gap.Recovery.Section8.ActualM23DynamicSplitFromM22
public import Gap.Recovery.Section8.M23SmallExcessLimit
public import Gap.Recovery.Section8.M23WeightedListSmall

@[expose] public noncomputable section

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

/- Original numbered environment 8.6: fixed_resolvent_m22; actual original source declaration YauGap.Recovery.actual_M22_fixed_uniform_shapes. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_resolvent_m22.{u} {c ci Ci C WC M δ B₀ D:ℝ}
    (hc:0<c)(hci:c<ci)(hii:ci≤Ci)(hCi:Ci<C)(ha:4*c≤C/96)(hWC:1≤WC)(hM:2≤M)(hWM:WC≤M)
    (hδ:0<δ)(hB₀:0≤B₀)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMW:2*commonBandLength c C≤M)(hMC:massConstant C*residence c C≤M)(hD:0≤D)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc ci Ci,f x=0)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D):
    ∃ (D₀:ℝ→ℝ→ℝ→ℝ) (P:ℝ),0≤P ∧ (∀ε b M,0≤D₀ ε b M) ∧ ∀ {ι:Type u}{n:ℕ}(hn:0<n)(hn₂:2≤n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s ι)(B:Transport.Range X (c/1536) (1536*C) T)(hT:T≤1)
      (hCut:4*cutoffTime T≤X.U)(hShort:(2^57:ℝ)*Real.exp 1920000*T^30≤1)
      (hSmall₂:(768*C)*(2^196:ℝ)*T^36≤1)(hN:(10^9:ℝ)*9≤ -Real.log T)
      (hLog:Real.log (768*C)≤3*(-Real.log T))
      (hCoeff:∀i∈X.indices,X.c i≤1)
      (hε:∀i∈X.indices,(X.component i).ε≤1)
      (hb:∀i∈X.indices,0<(X.component i).b)
      (hq:∀i∈X.indices,weightedH2Value p (X.component i).q≠0)
      (hXq:∀i∈X.indices,∀ᵐx∂weighted ρ,|weightedH2X p pair.1.continuous s (X.component i).q x|≤(X.component i).M)
      (y:ι→RoundDomain n)
      (hY:∀i∈X.indices,weightedH2Value p (X.component i).q=weightedH2X p pair.1.continuous s (y i))
      (K:ι→ℝ)
      (hK:∀i∈X.indices,‖weightedH2Value p (X.component i).q‖^2≤K i)
      (hE:∀i∈X.indices,(∫x,⟪A x (roundH2Gradient (X.component i).u x),roundH2Gradient (X.component i).u x⟫_ℝ∂weighted ρ)≤9*K i)
      (hL:∀i∈X.indices,⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ≤K i)
      (hY':∀i∈X.indices,s*‖roundH2Gradient (y i)‖^2≤K i)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hUpper:∀ᵐx∂round n,X.weight x≤WC)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)(hLaw:raw (ρ*W₀)=X.law)
      (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
      (hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGS:∀ᵐx∂round n,(G x=0∧dG x=0)∨1≤M*X.weight x)
      (hGW:∀ᵐx∂round n,(G x)^2≤M*X.weight x)
      {K₀ K₂:ℝ}(hK₀:0≤K₀)(hK₂:0≤K₂)
      (hSum:(∑i∈X.indices,X.c i*(D₀ (X.component i).ε (X.component i).b (X.component i).M*K i))≤K₀)
      (hNorm:(∑i∈X.indices,Real.sqrt (X.c i)*D₀ (X.component i).ε (X.component i).b (X.component i).M*Real.sqrt (K i))≤Real.sqrt K₀)
      (hInput:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let F₀:=actualM22Target u M
      (⨆ h:{h:ℝ//h∈Ioc 0 1},
        (∫⁻t,∫⁻x,ENNReal.ofReal (directionCost hn (h.val*t) ρ A
          (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient u x))∂round n∂logTime T)+
        ENNReal.ofReal s⁻¹*(mixedTime T h.val (RoundNormal.angularI n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))+
          mixedTime T h.val (RoundNormal.angularIHat n hn ρ A) F₀ W₀ (commonScaleFactor X (f^2))))
        ≤ ENNReal.ofReal (P*(K₀+K₂)) := by
  first
  | exact YauGap.Recovery.actual_M22_fixed_uniform_shapes
  | apply YauGap.Recovery.actual_M22_fixed_uniform_shapes <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

/- Original numbered environment 8.6: dynamic_resolvent_m22; actual original source declaration YauGap.Recovery.actual_M22_dynamic_uniform_shapes. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_dynamic_resolvent_m22.{u} {c ci Ci C WC M δ B₀ D:ℝ}
    (hc:0<c)(hci:c<ci)(hii:ci≤Ci)(hCi:Ci<C)(ha:4*c≤C/96)(hWC:1≤WC)(hM:2≤M)(hWM:WC≤M)
    (hδ:0<δ)(hB₀:0≤B₀)(hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)
    (hMC:massConstant C≤M)(hD:0≤D)
    {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc ci Ci,f x=0)(hDeriv:∀x,|deriv (M22CapProfile WC f) x|≤D):
    ∃ (D₀:ℝ→ℝ→ℝ→ℝ) (P:ℝ),0≤P ∧ (∀ε b M,0≤D₀ ε b M) ∧ ∀ {ι:Type u}{n:ℕ}(hn:0<n)(hn₂:2≤n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s ι)(B:Transport.Range X (c/1536) (1536*C) T)(hT:T≤1)
      (hCut:4*cutoffTime T≤X.U)(hShort:(2^57:ℝ)*Real.exp 1920000*T^30≤1)
      (hSmall₂:(768*C)*(2^196:ℝ)*T^36≤1)(hN:(10^9:ℝ)*9≤ -Real.log T)
      (hLog:Real.log (768*C)≤3*(-Real.log T))
      (hCoeff:∀i∈X.indices,X.c i≤1)
      (hε:∀i∈X.indices,(X.component i).ε≤1)
      (hb:∀i∈X.indices,0<(X.component i).b)
      (hq:∀i∈X.indices,weightedH2Value p (X.component i).q≠0)
      (hXq:∀i∈X.indices,∀ᵐx∂weighted ρ,|weightedH2X p pair.1.continuous s (X.component i).q x|≤(X.component i).M)
      (y:ι→RoundDomain n)
      (hY:∀i∈X.indices,weightedH2Value p (X.component i).q=weightedH2X p pair.1.continuous s (y i))
      (K:ι→ℝ)
      (hK:∀i∈X.indices,‖weightedH2Value p (X.component i).q‖^2≤K i)
      (hE:∀i∈X.indices,(∫x,⟪A x (roundH2Gradient (X.component i).u x),roundH2Gradient (X.component i).u x⟫_ℝ∂weighted ρ)≤9*K i)
      (hL:∀i∈X.indices,⟪weightedH2Value p (y i),weightedH2L p A pair.2.1.continuous (y i)⟫_ℝ+
        ⟪weightedH2Value p (X.component i).q,weightedH2L p A pair.2.1.continuous (X.component i).q⟫_ℝ≤K i)
      (hY':∀i∈X.indices,s*‖roundH2Gradient (y i)‖^2≤K i)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hUpper:∀ᵐx∂round n,X.weight x≤WC)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)(hLaw:raw (ρ*W₀)=X.law)
      (Wg:ℝ→Lp ℝ 2 (weighted ρ))(G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
      (hWgm:Measurable (fun t=>‖Wg t‖^2))(hdG:Measurable (Function.uncurry dG))
      (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)
      (hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
      (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
      (hGS:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x=0∧dG t x=0)∨1≤M*X.weight x)
      (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*X.weight x)
      {K₀ K₂:ℝ}(hK₀:0≤K₀)(hK₂:0≤K₂)
      (hSum:(∑i∈X.indices,X.c i*(D₀ (X.component i).ε (X.component i).b (X.component i).M*K i))≤K₀)
      (hNorm:(∑i∈X.indices,Real.sqrt (X.c i)*D₀ (X.component i).ε (X.component i).b (X.component i).M*Real.sqrt (K i))≤Real.sqrt K₀)
      (hInput:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂),
      let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let F₀ t:=actualM22Target (u t) M
      (⨆h:{h:ℝ//h∈Ioc 0 1},
        ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h.val*t) ρ A
          (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient (u t) x))∂round n)+
        ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h.val*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))∂logTime T)
        ≤ ENNReal.ofReal (P*(K₀+K₂)) := by
  first
  | exact YauGap.Recovery.actual_M22_dynamic_uniform_shapes
  | apply YauGap.Recovery.actual_M22_dynamic_uniform_shapes <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: fixed_accumulated_m23; actual original source declaration YauGap.Recovery.actual_M23_fixed_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_accumulated_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      (hCost:sourceCost Q T (M23GeneralDerivative A dg)≤ENNReal.ofReal K₁)
      (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂weighted ρ,G x^2≤M*Q.weight x)
      (hE:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
      (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L:=roundH2Gradient (∫t,J.graph B h t∂logTime T)
      (∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)+
      ENNReal.ofReal s*(∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L x)‖^2)∂round n)≤
      ENNReal.ofReal (E*h^(49/100:ℝ)*(P+K₁+K₂)) := by
  first
  | exact YauGap.Recovery.actual_M23_fixed_from_M22
  | apply YauGap.Recovery.actual_M23_fixed_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: fixed_before_m23; actual original source declaration YauGap.Recovery.actual_M23_fixed_before_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_before_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      (hCost:sourceCost Q T (M23GeneralDerivative A dg)≤ENNReal.ofReal K₁)
      (Wg:Lp ℝ 2 (weighted ρ))(G:Amb n→ℝ)(dG:Amb n→Amb n)
      (hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)
      (hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂round n,(G x)^2≤M*Q.weight x)
      (hInput:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
      (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
        (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (E*h^(49/100:ℝ)*(P+K₁+K₂)) := by
  first
  | exact YauGap.Recovery.actual_M23_fixed_before_from_M22
  | apply YauGap.Recovery.actual_M23_fixed_before_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: dynamic_before_m23; actual original source declaration YauGap.Recovery.actual_M23_dynamic_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_dynamic_before_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      (hCost:sourceCost Q T (M23GeneralDerivative A dg)≤ENNReal.ofReal K₁)
      (Wg:ℝ→Lp ℝ 2 (weighted ρ))(hWgm:StronglyMeasurable Wg)
      (G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
      (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)(hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
      (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
      (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*Q.weight x)
      (hInput:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂)
      (hM22:let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
        let F₀ t:=actualM22Target (u t) M
        (⨆r:{r:ℝ//r∈Ioc 0 1},
          ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (r.val*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
          ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂logTime T)
        ≤ENNReal.ofReal P),
      let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value (u t) x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient (u t) x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (E*h^(49/100:ℝ)*(P+K₁+K₂)) := by
  first
  | exact YauGap.Recovery.actual_M23_dynamic_from_M22
  | apply YauGap.Recovery.actual_M23_dynamic_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: fixed_accumulated_split_m23; actual original source declaration YauGap.Recovery.actual_M23_fixed_split_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_accumulated_split_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∃ D₃>0,∀ {n:ℕ}(hn:0<n){ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      {Y₁ Y₂:ℝ→Amb n→RoundBivector n}
      (hY₁:Measurable (Function.uncurry Y₁))(hY₂:Measurable (Function.uncurry Y₂))
      (hB₁:centralSource Q c C T Y₁)(hB₂:centralSource Q c C T Y₂)
      (hF₁:sourceCost Q T Y₁≠⊤)(hF₂:sourceCost Q T Y₂≠⊤)
      (hSplit:∀ᵐt∂logTime T,M23GeneralDerivative A dg t=ᵐ[weighted ρ]Y₁ t+Y₂ t)
      (hCost:sourceCost Q T Y₁≤ENNReal.ofReal K₁)
      {L₀:ℝ}(hL₀:0≤L₀)(B':Transport.Range Q (c*Real.exp (-L₀)) (C*Real.exp L₀) T)
      (N:(Fin (Module.finrank ℝ (RoundBivector n)))→ℝ→ℝ)
      (hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component (stdOrthonormalBasis ℝ (RoundBivector n)) Y₂ j t) (N j t))
      (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)(hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂weighted ρ,G x^2≤M*Q.weight x)
      (hE:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
      (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L:=roundH2Gradient (∫t,J.graph B h t∂logTime T)
      (∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)+
      ENNReal.ofReal s*(∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L x)‖^2)∂round n)≤
      ENNReal.ofReal (2*E*h^(49/100:ℝ)*(P+K₁+K₂))+
      16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (2*M*M20NearConstant c C 1 L₀+4*δ*B₀^2*D₃)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal (2*M*residence c C)*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂) := by
  first
  | exact YauGap.Recovery.actual_M23_fixed_split_from_M22
  | apply YauGap.Recovery.actual_M23_fixed_split_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: fixed_before_split_m23; actual original source declaration YauGap.Recovery.actual_M23_fixed_before_split_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_before_split_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      {Y₁ Y₂:ℝ→Amb n→RoundBivector n}
      (hY₁:Measurable (Function.uncurry Y₁))(hY₂:Measurable (Function.uncurry Y₂))
      (hB₁:centralSource Q c C T Y₁)(hB₂:centralSource Q c C T Y₂)
      (hF₁:sourceCost Q T Y₁≠⊤)(hF₂:sourceCost Q T Y₂≠⊤)
      (hSplit:∀ᵐt∂logTime T,M23GeneralDerivative A dg t=ᵐ[weighted ρ]Y₁ t+Y₂ t)
      (hCost:sourceCost Q T Y₁≤ENNReal.ofReal K₁)
      {L₀:ℝ}(hL₀:0≤L₀)(B':Transport.Range Q (c*Real.exp (-L₀)) (C*Real.exp L₀) T)
      (N:(Fin (Module.finrank ℝ (RoundBivector n)))→ℝ→ℝ)
      (hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component (stdOrthonormalBasis ℝ (RoundBivector n)) Y₂ j t) (N j t))
      (Wg:Lp ℝ 2 (weighted ρ))(G:Amb n→ℝ)(dG:Amb n→Amb n)
      (hWg:Wg=ᵐ[weighted ρ]G)(hG:VolumeHOne G dG)
      (hGB:∀ᵐx∂round n,|G x|≤B₀)
      (hGW:∀ᵐx∂round n,(G x)^2≤M*Q.weight x)
      (hInput:‖Wg‖^2+(∫x,weakStressEnergyDensity A dG x∂weighted ρ)≤K₂)
      (hM22:let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
        (⨆ r:{r:ℝ//r∈Ioc 0 1},spatial (round n) T (projectedMass hn (fun _=>roundH2Gradient u) r.val ρ A W profile)+
        ENNReal.ofReal s⁻¹*(mixedTime T r.val (RoundNormal.angularI n hn ρ A) (actualM22Target u M) W profile+
          mixedTime T r.val (RoundNormal.angularIHat n hn ρ A) (actualM22Target u M) W profile))≤ENNReal.ofReal P),
      let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm Wg
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value u x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient u x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (2*E*h^(49/100:ℝ)*(P+K₁+K₂))+
        16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (M*(4*massConstant (C*Real.exp L₀)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂) := by
  first
  | exact YauGap.Recovery.actual_M23_fixed_before_split_from_M22
  | apply YauGap.Recovery.actual_M23_fixed_before_split_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct

/- Original numbered environment 8.6: dynamic_before_split_m23; actual original source declaration YauGap.Recovery.actual_M23_dynamic_split_from_M22. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_dynamic_before_split_m23 {c C M₀ M B₀ δ D:ℝ}(hc:0<c)(hcc:c≤C)(hM₀:0≤M₀)(hM:0≤M)(hB₀:0≤B₀)(hδ:0<δ)(hBM:B₀≤M)(hD:0≤D):
    ∃ E≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}(Q:CommonPhysicalSources hn p pair s ι)
      (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M₀)
      {W:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=Q.law){profile:ℝ→Amb n→ℝ}(m:CommonMask Q c C T D profile)
      (hV:∀t∈Ioc 0 T,J.v t=ᵐ[weighted ρ]W*profile t)
      {dg:ℝ→Amb n→Amb n}(hdg:Measurable (Function.uncurry dg))(hWeak:∀t∈Ioc 0 T,VolumeHOne (J.g t) (dg t))
      (hBand:centralSource Q c C T (M23GeneralDerivative A dg))(hFin:sourceCost Q T (M23GeneralDerivative A dg)≠⊤)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (hT:T≤1){h K₁ K₂ P:ℝ}(hh:h∈Ioc 0 1)(hU:2*(1+h)*T≤Q.U)(hK₁:0≤K₁)(hK₂:0≤K₂)(hP:0≤P)
      {Y₁ Y₂:ℝ→Amb n→RoundBivector n}
      (hY₁:Measurable (Function.uncurry Y₁))(hY₂:Measurable (Function.uncurry Y₂))
      (hB₁:centralSource Q c C T Y₁)(hB₂:centralSource Q c C T Y₂)
      (hF₁:sourceCost Q T Y₁≠⊤)(hF₂:sourceCost Q T Y₂≠⊤)
      (hSplit:∀ᵐt∂logTime T,M23GeneralDerivative A dg t=ᵐ[weighted ρ]Y₁ t+Y₂ t)
      (hCost:sourceCost Q T Y₁≤ENNReal.ofReal K₁)
      {L₀:ℝ}(hL₀:0≤L₀)(B':Transport.Range Q (c*Real.exp (-L₀)) (C*Real.exp L₀) T)
      (N:(Fin (Module.finrank ℝ (RoundBivector n)))→ℝ→ℝ)
      (hN:∀j,Integrable (fun t=>(N j t)^2) (logTime T))
      (hDual:∀j,∀ᵐt∂logTime T,0≤N j t∧DualBound t (ρ*M20Component (stdOrthonormalBasis ℝ (RoundBivector n)) Y₂ j t) (N j t))
      (Wg:ℝ→Lp ℝ 2 (weighted ρ))(hWgm:StronglyMeasurable Wg)
      (G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
      (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)(hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
      (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
      (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*Q.weight x)
      (hInput:(∫⁻t,ENNReal.ofReal (‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ))∂logTime T)≤ENNReal.ofReal K₂)
      (hM22:let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
        let F₀ t:=actualM22Target (u t) M
        (⨆r:{r:ℝ//r∈Ioc 0 1},
          ∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (r.val*t) ρ A (W*profile t) x (roundH2Gradient (u t) x))∂round n)+
          ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n))+
          ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r.val*t) (F₀ t∘radial n) ((W*profile t)∘radial n)))∂logTime T)
        ≤ENNReal.ofReal P),
      let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
      let L t:=roundH2Gradient (J.graph B h t)
      (∫⁻t,∫⁻x,ENNReal.ofReal ((roundH2Value (u t) x)^2*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)+
      ENNReal.ofReal s*(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (roundH2Gradient (u t) x) (L t x)‖^2)∂round n∂logTime T)≤
      ENNReal.ofReal (2*E*h^(49/100:ℝ)*(P+K₁+K₂))+
        16*(1+ENNReal.ofReal δ⁻¹)*
        (ENNReal.ofReal (M*(4*massConstant (C*Real.exp L₀)/(1-Real.exp (-1)))+16*δ*B₀^2)*ENNReal.ofReal ((∑j,∫t,(N j t)^2∂logTime T)/s)+
      ENNReal.ofReal M*ENNReal.ofReal (transportConstant C*Real.exp (-(Comparison.rate*L₀^2)))*sourceCost Q T Y₂) := by
  first
  | exact YauGap.Recovery.actual_M23_dynamic_split_from_M22
  | apply YauGap.Recovery.actual_M23_dynamic_split_from_M22 <;> assumption
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open Set Filter MeasureTheory
open scoped ENNReal Topology

/- Original numbered environment 8.6: fixed_h_small_excess_m23; actual original source declaration YauGap.Recovery.actual_M23_small_excess_limit. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_fixed_h_small_excess_m23 {C M:ℝ}{q main d K:ℕ→ℝ≥0∞}{H A:ℝ≥0∞}{D:ℝ→ℝ}
    (hH:H≠⊤)(hA:A≠⊤)(hd:Tendsto d atTop (𝓝 0))(hK:∀ᶠk in atTop,K k≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,q k≤main k+A*(ENNReal.ofReal (D L)*d k+
           ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k)):
    Tendsto (fun k=>q k-main k) atTop (𝓝 0) := by
  exact YauGap.Recovery.actual_M23_small_excess_limit (C:=C) (M:=M) (q:=q) (main:=main) (d:=d) (K:=K) (H:=H) (A:=A) (D:=D) hH hA hd hK hB
end
end YauGap.Recovery

namespace YauGap.Recovery
section
open Set Filter MeasureTheory
open scoped ENNReal Topology

/- Original numbered environment 8.6: weighted_list_small_excess_m23; actual original source declaration YauGap.Recovery.actual_M23_weighted_list_small_limit. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_8_6_weighted_list_small_excess_m23 {ι:ℕ→Type*}(I:(k:ℕ)→Finset (ι k))
    (w q main d K:(k:ℕ)→ι k→ℝ≥0∞){C M:ℝ}{H A:ℝ≥0∞}{D:ℝ→ℝ}
    (hH:H≠⊤)(hA:A≠⊤)
    (hd:Tendsto (fun k=>∑i∈I k,w k i*d k i) atTop (𝓝 0))
    (hK:∀ᶠk in atTop,(∑i∈I k,w k i*K k i)≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,∀i∈I k,q k i≤main k i+
      A*(ENNReal.ofReal (D L)*d k i+ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k i)):
    Tendsto (fun k=>(∑i∈I k,w k i*q k i)-(∑i∈I k,w k i*main k i)) atTop (𝓝 0) := by
  exact YauGap.Recovery.actual_M23_weighted_list_small_limit I w q main d K (C:=C) (M:=M) (H:=H) (A:=A) (D:=D) hH hA hd hK hB
end
end YauGap.Recovery

