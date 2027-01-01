module
public import Gap.Recovery.ActualM22FixedUniformCostRow
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedRetained
public import Gap.Recovery.Section10.ActualCommonM21ScaleAlgebra

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

/-- Single actual common row of M21, in the physical real trace units
required by the original fixed M22 proof. -/
theorem actual_M22_single_accumulated_trace {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0, ∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(B:Transport.Range X c C T)(hT:T≤1)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
      {f:ℝ→ℝ}(hf:Continuous f)(hF:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (J:ActualP31CommonJet B f) {h:ℝ}(hh:h∈Ioc 0 1)
      {K K₁:ℝ}(hK:0≤K)(hK₁:0≤K₁)
      (hAngle:∀β∈Ioc (0:ℝ) 1,mixedTime T β (RoundNormal.angularIHat n hn ρ A) W₀ W₀
        (commonScaleFactor X (fun v=>f v^2))≤ENNReal.ofReal (s*K))
      (hCost:sourceCost X T (actualP31CommonDerivative J)≤ENNReal.ofReal K₁),
      let U:=roundH2Gradient (∫t,actualP31CommonGraph J h t∂logTime T)
      (∫x,X.weight x*⟪A x (U x),U x⟫_ℝ∂weighted ρ)≤
        (2*(transportConstant C*residence c C*K₁+D*K))*h^(49/100:ℝ):=by
  obtain ⟨D,hD,hTrace⟩:=actual_common_M21_accumulated_retained hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair X B hT hSmall W₀ hW₀ hW f hf hF hSupp J h hh K K₁ hK hK₁ hAngle hCost U
  have hs:=B.hs
  let I:Finset ℕ:={0}
  let m:ℕ→ℝ≥0∞:=fun _=>1
  let Q:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)):=fun _=>X
  let hB (i:ℕ)(_hi:i∈I):Transport.Range (Q i) c C T:=B
  let J₀ (i:ℕ)(hi:i∈I):ActualP31CommonJet (hB i hi) f:=J
  have hTrace':(∫⁻x,ENNReal.ofReal (W₀ x*⟪A x (U x),U x⟫_ℝ)∂weighted ρ)≤
      ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K₁+
          ENNReal.ofReal (D*s*h^(49/100:ℝ)*(s*K)))):=by
    have hAngle':∀β∈Ioc (0:ℝ) 1,(∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) W₀ W₀
        (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal (s*K):=by
      intro β hβ; simpa [I,m,Q] using hAngle β hβ
    have hS:(∑i∈I.attach,m i.val*sourceCost (Q i.val) T (actualP31CommonDerivative (J₀ i.val i.property)))≤ENNReal.ofReal K₁:=by
      change (∑i∈I.attach,m i.val*sourceCost X T (actualP31CommonDerivative J))≤_
      simp only [m,one_mul,Finset.sum_const,Finset.card_attach, I,Finset.card_singleton,one_nsmul]
      exact hCost
    have hTrace'':=hTrace hn I m (fun _ _=>by simp [m]) Q hs hSmall hT
      (fun _=>W₀) (fun _ _=>hW₀) (fun _ _=>hW) hf hF hSupp hB J₀ hh (mul_nonneg hs.le hK) hK₁
      hAngle' (fun _ _=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCost) hS
    change (∑i∈I.attach,m i.val*(∫⁻x,ENNReal.ofReal (W₀ x*⟪A x (U x),U x⟫_ℝ)∂weighted ρ))≤_ at hTrace''
    simp only [m,one_mul,Finset.sum_const,Finset.card_attach,I,Finset.card_singleton,one_nsmul] at hTrace''
    exact hTrace''
  rw [←actual_P31_weighted_trace_ofReal (X:=X) W₀ hW₀ hW (Lp.memLp U)] at hTrace'
  have hBound:=hTrace'.trans (commonM21_accumulated_scale_algebra hc hcc hD hs hh hK hK₁)
  have hT0:0≤transportConstant C:=by unfold transportConstant massConstant;have hC:=hc.trans_le hcc;positivity
  have hRes:=residence_nonneg hc hcc
  have hR:0≤(2*(transportConstant C*residence c C*K₁+D*K))*h^(49/100:ℝ):=mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg hT0 hRes) hK₁) (mul_nonneg hD hK))) (Real.rpow_nonneg hh.1.le _)
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp hBound
end YauGap.Recovery
