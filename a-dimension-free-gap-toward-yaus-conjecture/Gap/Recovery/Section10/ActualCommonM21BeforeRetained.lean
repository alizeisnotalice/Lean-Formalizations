module
public import Gap.Recovery.Section10.ActualCommonM21Before
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_before_retained {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(Q:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hT:∀i∈I,2*T≤(Q i).U)(hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:ℕ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i∈I,Transport.Range (Q i) c C T)(J:∀i (hi:i∈I),ActualP31CommonJet (B i hi) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M K:ℝ}(hM:0≤M)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)
      (hFin:∀i (hi:i∈I),sourceCost (Q i) T (actualP31CommonDerivative (J i hi))≠⊤)
      (hCost:(∑i∈I.attach,m i.val*sourceCost (Q i.val) T (actualP31CommonDerivative (J i.val i.property)))≤ENNReal.ofReal K),
      recoveryBracket I m T (fun i t=>if hi:i∈I then ∫⁻x,ENNReal.ofReal (W i x*⟪A x
        (roundH2Gradient (actualP31CommonGraph (J i hi) h t) x),
        roundH2Gradient (actualP31CommonGraph (J i hi) h t) x⟫_ℝ)∂weighted ρ else 0)≤
      ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))):=by
  obtain ⟨D,hD,hBefore⟩:=actual_common_M21_before hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair I m Q hs hT hSmall W hW hWL f hf hfB hSupp B J h hh M K hM hK hAngle hFin hCost
  classical
  by_cases hI:I.Nonempty
  · obtain ⟨i₀,hi₀⟩:=hI
    let j(i:ℕ):{i // i∈I}:=if hi:i∈I then ⟨i,hi⟩ else ⟨i₀,hi₀⟩
    let Q' i:=Q (j i).val
    let B' i:=B (j i).val (j i).property
    let J' i:=J (j i).val (j i).property
    have hj(i:ℕ)(hi:i∈I):j i=⟨i,hi⟩:=by simp [j,hi]
    have hT' :∀i∈I,2*T≤(Q' i).U:=by intro i hi;simpa only [Q',hj i hi] using hT i hi
    have hWL':∀i∈I,W i=ᵐ[weighted ρ](Q' i).weight:=by intro i hi;simpa only [Q',hj i hi] using hWL i hi
    have hAngle':∀β∈Ioc (0:ℝ) 1,
      (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q' i) (fun v=>f v^2)))≤ENNReal.ofReal M:=by
      intro β hβ
      convert hAngle β hβ using 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Q',hj i hi]
    have hFin':∀i∈I,sourceCost (Q' i) T (actualP31CommonDerivative (J' i))≠⊤:=by
      intro i hi
      change sourceCost (Q (j i).val) T (actualP31CommonDerivative (J (j i).val (j i).property))≠⊤
      rw [hj i hi]
      exact hFin i hi
    have hCost':(∑i∈I,m i*sourceCost (Q' i) T (actualP31CommonDerivative (J' i)))≤ENNReal.ofReal K:=by
      refine le_trans ?_ hCost
      rw [←Finset.sum_attach I (fun i=>m i*sourceCost (Q' i) T (actualP31CommonDerivative (J' i)))]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i hi
      change m i.val*sourceCost (Q (j i.val).val) T (actualP31CommonDerivative (J (j i.val).val (j i.val).property)) = _
      rw [hj i.val i.property]
    have hB':=hBefore hn I m Q' hs hT' hSmall W hW hWL' hf hfB hSupp B' J' hh hM hK hAngle' hFin' hCost'
    refine (recoveryBracket_mono_ae I m T ?_).trans hB'
    intro i hi
    apply ae_of_all
    intro t
    dsimp only
    rw [dif_pos hi]
    change _ ≤ (∫⁻x,ENNReal.ofReal (W i x*⟪A x (roundH2Gradient (actualP31CommonGraph (J (j i).val (j i).property) h t) x),roundH2Gradient (actualP31CommonGraph (J (j i).val (j i).property) h t) x⟫_ℝ)∂weighted ρ)
    rw [hj i hi]
  · have he:I=∅:=Finset.not_nonempty_iff_eq_empty.mp hI
    simp [he,recoveryBracket]
end YauGap.Recovery
