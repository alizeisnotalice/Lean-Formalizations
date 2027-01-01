module
public import Gap.Recovery.Section10.ActualCommonM21BeforeRetained
public import Gap.Recovery.ActualM22SingleTrace
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31PrimitiveIntegral

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal

set_option maxHeartbeats 4000000 in
theorem actual_M22_single_before_trace {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(B:Transport.Range X c C T)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hF:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (J:ActualP31CommonJet B f) {h:ℝ}(hh:h∈Ioc 0 1)
      {K K₁:ℝ}(hK:0≤K)(hK₁:0≤K₁)
      (hAngle:∀β∈Ioc (0:ℝ) 1,mixedTime T β (RoundNormal.angularIHat n hn ρ A) W₀ W₀
        (commonScaleFactor X (fun v=>f v^2))≤ENNReal.ofReal (s*K))
      (hCost:sourceCost X T (actualP31CommonDerivative J)≤ENNReal.ofReal K₁),
      (∫⁻t,ENNReal.ofReal (if ht:t∈Ioc 0 T then ∫x,X.weight x*⟪A x
        (roundH2Gradient (actualP31CommonPrimitive J h t hh.1 ht) x),
        roundH2Gradient (actualP31CommonPrimitive J h t hh.1 ht) x⟫_ℝ∂weighted ρ else 0)∂logTime T)≤
      ENNReal.ofReal ((2*(transportConstant C*K₁+D*K))*h^(49/100:ℝ)):=by
  obtain ⟨D,hD,hTrace⟩:=actual_common_M21_before_retained hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair X B hSmall W₀ hW₀ hW f hf hF hSupp J h hh K K₁ hK hK₁ hAngle hCost
  have hs:=B.hs
  let I:Finset ℕ:={0}
  let m:ℕ→ℝ≥0∞:=fun _=>1
  let Q:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)):=fun _=>X
  let hB (i:ℕ)(_hi:i∈I):Transport.Range (Q i) c C T:=B
  let J₀ (i:ℕ)(hi:i∈I):ActualP31CommonJet (hB i hi) f:=J
  let U t:=roundH2Gradient (actualP31CommonGraph J h t)
  have hAngle':∀β∈Ioc (0:ℝ) 1,(∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) W₀ W₀
    (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal (s*K):=by
    intro β hβ
    simpa [I,m,Q] using hAngle β hβ
  have hS:(∑i∈I.attach,m i.val*sourceCost (Q i.val) T (actualP31CommonDerivative (J₀ i.val i.property)))≤ENNReal.ofReal K₁:=by
    change (∑i∈I.attach,m i.val*sourceCost X T (actualP31CommonDerivative J))≤_
    simp only [m,one_mul,Finset.sum_const,Finset.card_attach,I,Finset.card_singleton,one_nsmul]
    exact hCost
  have hA:=hTrace hn I m Q hs (fun _ _=>B.hU) hSmall
    (fun _=>W₀) (fun _ _=>hW₀) (fun _ _=>hW) hf hF hSupp hB J₀ hh (mul_nonneg hs.le hK) hK₁
    hAngle' (fun _ _=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCost) hS
  unfold recoveryBracket at hA
  simp only [I,m,Q,J₀,Finset.sum_singleton,one_mul,dif_pos (Finset.mem_singleton_self 0)] at hA
  have hA':(∫⁻t,∫⁻x,ENNReal.ofReal (W₀ x*⟪A x (U t x),U t x⟫_ℝ)∂weighted ρ∂logTime T)≤
      ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K₁+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*(s*K)))):=hA
  have hEq:(∫⁻t,ENNReal.ofReal (if ht:t∈Ioc 0 T then ∫x,X.weight x*⟪A x
        (roundH2Gradient (actualP31CommonPrimitive J h t hh.1 ht) x),
        roundH2Gradient (actualP31CommonPrimitive J h t hh.1 ht) x⟫_ℝ∂weighted ρ else 0)∂logTime T)=
      ∫⁻t,∫⁻x,ENNReal.ofReal (W₀ x*⟪A x (U t x),U t x⟫_ℝ)∂weighted ρ∂logTime T:=by
    apply lintegral_congr_ae
    filter_upwards [ae_time T] with t ht
    rw [dif_pos ht,←actualP31CommonGraph_at J hh.1 ht]
    exact actual_P31_weighted_trace_ofReal (X:=X) W₀ hW₀ hW (Lp.memLp (U t))
  rw [hEq]
  refine hA'.trans ?_
  have hC:0<C:=hc.trans_le hcc
  have hTr:0≤transportConstant C:=by unfold transportConstant massConstant;positivity
  have hpow:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  have hp₂:0≤h^(2*Comparison.gainExponent):=Real.rpow_nonneg hh.1.le _
  have hp:h^(2*Comparison.gainExponent)≤h^(49/100:ℝ):=
    Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by unfold Comparison.gainExponent;norm_num)
  rw [←ENNReal.ofReal_mul (sq_nonneg s),←ENNReal.ofReal_mul (by positivity:0≤s^2*(transportConstant C*h^(2*Comparison.gainExponent))),
    ←ENNReal.ofReal_add (by positivity:0≤s^2*(transportConstant C*h^(2*Comparison.gainExponent))*K₁)
      (by positivity:0≤D*s*h^(49/100:ℝ)*(s*K)),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have he:s⁻¹^2*(2*(s^2*(transportConstant C*h^(2*Comparison.gainExponent))*K₁+D*s*h^(49/100:ℝ)*(s*K)))=
      2*(transportConstant C*K₁*h^(2*Comparison.gainExponent)+D*K*h^(49/100:ℝ)):=by field_simp [hs.ne'] <;> ring
  rw [he]
  calc
    _≤2*(transportConstant C*K₁*h^(49/100:ℝ)+D*K*h^(49/100:ℝ)):=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) le_rfl) (by norm_num)
    _=_:=by ring
end YauGap.Recovery
