module
public import Gap.Recovery.Section10.ActualCommonM21FiniteJoint
public import Gap.Recovery.Section10.ActualCommonM21FiniteCost
public import Gap.Recovery.Section10.PhaseBracketFatou
public import Gap.Recovery.ActualPhaseP31PrimitiveIntegral
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_before {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
      (I:Finset ℕ)(m:ℕ→ℝ≥0∞)(Q:ℕ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hT:∀i∈I,2*T≤(Q i).U)(hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)
      (W:ℕ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:ContDiff ℝ ∞ f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i,Transport.Range (Q i) c C T)(J:∀i,ActualP31CommonJet (B i) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M K:ℝ}(hM:0≤M)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)
      (hFin:∀i∈I,sourceCost (Q i) T (actualP31CommonDerivative (J i))≠⊤)
      (hCost:(∑i∈I,m i*sourceCost (Q i) T (actualP31CommonDerivative (J i)))≤ENNReal.ofReal K),
      recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*⟪A x
        (roundH2Gradient (actualP31CommonGraph (J i) h t) x),
        roundH2Gradient (actualP31CommonGraph (J i) h t) x⟫_ℝ)∂weighted ρ)≤
      ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))):=by
  obtain ⟨D,hD,hJoint⟩:=actual_common_M21_finite_joint hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair I m Q hs hT hSmall W hW hWL f hf hfB hSupp B J h hh M K hM hK hAngle hFin hCost
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let F N i t:=∫⁻x,ENNReal.ofReal (W i x*⟪A x
    (gradS (fun y=>∫v in shortDyadicFraction h N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*(J i).val t z) y) x),
    gradS (fun y=>∫v in shortDyadicFraction h N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*(J i).val t z) y) x⟫_ℝ)∂τ
  let U i t:=roundH2Gradient (s • actualP31CommonGraph (J i) h t)
  let Hcost i t:=∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i t x),U i t x⟫_ℝ)∂τ
  let C₀:=2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
        ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))
  have hB(N:ℕ):recoveryBracket I m T (F N)≤C₀:=hJoint hn I m Q hs hT hSmall W hW hWL hf hfB hSupp B J hh hM hK hAngle hFin hCost N
  have hGi(i:ℕ)(t:ℝ):Integrable ((J i).val t) τ:=by
    apply Integrable.of_bound (Measurable.of_uncurry_left (J i).measurable_val).aestronglyMeasurable 2
    exact ae_of_all _ fun x=>by rw [Real.norm_of_nonneg ((J i).bounded t x).1];exact ((J i).bounded t x).2
  have hG₂(i:ℕ)(t:ℝ):MemLp (fun x=>ρ x*(J i).val t x) 2 (round n):=by
    apply MemLp.of_bound (pair.1.continuous.measurable.mul (Measurable.of_uncurry_left (J i).measurable_val)).aestronglyMeasurable (p.upper*2)
    filter_upwards [round_support n] with x hx
    change ‖ρ x*(J i).val t x‖≤p.upper*2
    rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le,Real.norm_of_nonneg ((J i).bounded t x).1]
    exact mul_le_mul (p.le_upper x hx) ((J i).bounded t x).2 ((J i).bounded t x).1 ((pair.2.2.2 x hx).1.le.trans (p.le_upper x hx))
  have hMeas(N i:ℕ)(hi:i∈I):∃ Z:ℝ→ℝ≥0∞,Measurable Z∧∀ t>0,Z t=F N i t:=
    actual_common_M21_finite_cost_measurable hn pair (J i).measurable_val (hGi i) (hG₂ i) (hW i hi).meas hh.1 N
  classical
  let Z(N i:ℕ):ℝ→ℝ≥0∞:=if hi:i∈I then Classical.choose (hMeas N i hi) else fun _=>0
  have hZ(N i:ℕ):Measurable (Z N i):=by
    by_cases hi:i∈I
    · unfold Z;rw [dif_pos hi];exact (Classical.choose_spec (hMeas N i hi)).1
    · unfold Z;rw [dif_neg hi];exact measurable_const
  have hZE(N i:ℕ)(hi:i∈I)(t:ℝ)(ht:0<t):Z N i t=F N i t:=by
    unfold Z;rw [dif_pos hi]
    exact (Classical.choose_spec (hMeas N i hi)).2 t ht
  have hZB(N:ℕ):recoveryBracket I m T (Z N)≤C₀:=by
    refine (recoveryBracket_mono_ae I m T (G:=F N) ?_).trans (hB N)
    intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    rw [hZE N i hi t ht.1]
  have hLim(i:ℕ)(hi:i∈I):∀ᵐt∂logTime T,Tendsto (fun N=>Z N i t) atTop (𝓝 (Hcost i t)):=by
    obtain ⟨M₀,hM₀⟩:=(hW i hi).bdd
    let M₁:=max M₀ 1
    have hM₁:0<M₁:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hWB:∀x,‖x‖=Real.sqrt n→W i x∈Icc 0 M₁:=by
      intro x hx
      exact ⟨(hW i hi).pos x hx,(le_abs_self _).trans ((hM₀ x hx).trans (le_max_left _ _))⟩
    filter_upwards [Comparison.ae_time T] with t ht
    simp_rw [hZE _ i hi t ht.1]
    have h:=phase_dyadic_gradient_limit_bounded hn (actualP31CommonSourceLp (J i) t ht) pair p (hW i hi).meas hM₁ hWB hh.1 ht.1
    change Tendsto (fun N=>F N i t) atTop (𝓝 (Hcost i t))
    unfold Hcost U
    rw [actualP31CommonGraph_at (J i) hh.1 ht]
    unfold actualP31CommonPrimitive closedRecoveryPrimitive
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    exact h
  have hBound:=phase_recoveryBracket_fatou I m T hZ hLim hZB
  let a:=ENNReal.ofReal (s⁻¹^2)
  let V i t:=roundH2Gradient (actualP31CommonGraph (J i) h t)
  have he(i:ℕ)(t:ℝ):(∫⁻x,ENNReal.ofReal (W i x*⟪A x (V i t x),V i t x⟫_ℝ)∂τ)=a*Hcost i t:=by
    unfold Hcost
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hCoe:V i t=s⁻¹ • U i t:=by unfold V U;rw [map_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
    have hc':V i t=ᵐ[round n] fun x=>s⁻¹ • U i t x:=by rw [hCoe];exact Lp.coeFn_smul _ _
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hc'] with x hx
    rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right]
    change _=ENNReal.ofReal (s⁻¹^2)*ENNReal.ofReal (W i x*⟪A x (U i t x),U i t x⟫_ℝ)
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hRep:recoveryBracket I m T (fun i t=>∫⁻x,ENNReal.ofReal (W i x*⟪A x (V i t x),V i t x⟫_ℝ)∂τ)=a*recoveryBracket I m T Hcost:=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [he i]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold a
    ac_rfl
  exact hRep.le.trans (mul_le_mul' le_rfl hBound)
end YauGap.Recovery
