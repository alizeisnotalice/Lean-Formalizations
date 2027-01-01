module
public import Gap.Recovery.Section10.ActualCommonM21Accumulated
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 1500000 in
theorem actual_common_M21_accumulated_retained {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(hm:∀i∈I,m i≠⊤)(Q:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)(hT:T≤1)
      (W:ℕ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:Continuous f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i∈I,Transport.Range (Q i) c C T)(J:∀i (hi:i∈I),ActualP31CommonJet (B i hi) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M K:ℝ}(hM:0≤M)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)
      (hFin:∀i (hi:i∈I),sourceCost (Q i) T (actualP31CommonDerivative (J i hi))≠⊤)
      (hCost:(∑i∈I.attach,m i.val*sourceCost (Q i.val) T (actualP31CommonDerivative (J i.val i.property)))≤ENNReal.ofReal K),
      let U (i:{i//i∈I}):=roundH2Gradient (∫t,actualP31CommonGraph (J i.val i.property) h t∂logTime T)
      (∑i∈I.attach,m i.val*(∫⁻x,ENNReal.ofReal (W i.val x*⟪A x (U i x),U i x⟫_ℝ)∂weighted ρ))≤
        ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
          ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))):=by
  obtain ⟨D,hD,hCore⟩:=actual_common_M21_accumulated hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair I m hm Q hs hSmall hT W hW hWL f hf hfB hSupp B J h hh M K hM hK hAngle hFin hCost U
  have hAngle':∀β∈Ioc (0:ℝ) 1,
      (∑i∈I.attach,m i.val*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i.val) (W i.val) (commonScaleFactor (Q i.val) (fun v=>f v^2)))≤ENNReal.ofReal M:=by
    intro β hβ
    rw [Finset.sum_attach I (fun i=>m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))]
    exact hAngle β hβ
  exact hCore hn I.attach (fun i=>m i.val) (fun i _=>hm i.val i.property) (fun i=>Q i.val) hs hSmall hT
    (fun i=>W i.val) (fun i _=>hW i.val i.property) (fun i _=>hWL i.val i.property) hf hfB hSupp
    (fun i=>B i.val i.property) (fun i=>J i.val i.property) hh hM hK hAngle' (fun i _=>hFin i.val i.property) hCost
end YauGap.Recovery
