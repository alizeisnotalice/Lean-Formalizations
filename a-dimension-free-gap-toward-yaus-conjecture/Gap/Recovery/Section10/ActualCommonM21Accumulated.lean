module
public import Gap.Recovery.Section10.ActualCommonM21TruncatedSplit
public import Gap.Recovery.Section10.ActualCommonM21GraphLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 3500000 in
theorem actual_common_M21_accumulated {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0,∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s T:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{κ:Type*}
      (I:Finset κ)(m:κ→ℝ≥0∞)(hm:∀i∈I,m i≠⊤)(Q:κ→CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))(hs:0<s)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*T^48≤1)(hT:T≤1)
      (W:κ→Amb n→ℝ)(hW:∀i∈I,Charge (W i))(hWL:∀i∈I,W i=ᵐ[weighted ρ](Q i).weight)
      {f:ℝ→ℝ}(hf:Continuous f)(hfB:∀v,|f v|≤1)(hSupp:∀v,f v≠0→c≤v∧v≤C)
      (B:∀i,Transport.Range (Q i) c C T)(J:∀i,ActualP31CommonJet (B i) f)
      {h:ℝ}(hh:h∈Ioc 0 1){M K:ℝ}(hM:0≤M)(hK:0≤K)
      (hAngle:∀β∈Ioc (0:ℝ) 1,
        (∑i∈I,m i*mixedTime T β (RoundNormal.angularIHat n hn ρ A) (W i) (W i) (commonScaleFactor (Q i) (fun v=>f v^2)))≤ENNReal.ofReal M)
      (hFin:∀i∈I,sourceCost (Q i) T (actualP31CommonDerivative (J i))≠⊤)
      (hCost:(∑i∈I,m i*sourceCost (Q i) T (actualP31CommonDerivative (J i)))≤ENNReal.ofReal K),
      let U i:=roundH2Gradient (∫t,actualP31CommonGraph (J i) h t∂logTime T)
      (∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i x),U i x⟫_ℝ)∂weighted ρ))≤
        ENNReal.ofReal (s⁻¹^2)*(2*(ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))*ENNReal.ofReal K+
          ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))):=by
  obtain ⟨D,hD,hNormal⟩:=actual_common_M21_accumulated_normal hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s T p pair κ I m hm Q hs hSmall hT W hW hWL f hf hfB hSupp B J h hh M K hM hK hAngle hFin hCost U
  let τ:=weighted ρ
  let μ:=logTime T
  let β N:=shortDyadicFraction h N
  let H N i:=roundH2Gradient (∫t,commonM21TruncatedGraph (J i) h (β N) t∂μ)
  let V i:=roundH2Gradient (s • (∫t,actualP31CommonGraph (J i) h t∂μ))
  let F N i:=∫⁻x,ENNReal.ofReal (W i x*⟪A x (H N i x),H N i x⟫_ℝ)∂τ
  let F₀ i:=∫⁻x,ENNReal.ofReal (W i x*⟪A x (V i x),V i x⟫_ℝ)∂τ
  let G N i:=∫⁻x,ENNReal.ofReal (W i x*roundBivectorStressQuad n A x
    (∑q∈Finset.range N,∫t,(∫l in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ A ((J i).val t) l x)∂μ))∂τ
  let S₀:=ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*residence c C*h^(2*Comparison.gainExponent))
  let cost i:=sourceCost (Q i) T (actualP31CommonDerivative (J i))
  let Cap:=2*(S₀*ENNReal.ofReal K+ENNReal.ofReal (D*s*h^(49/100:ℝ)*M))
  have hBound(N:ℕ):(∑i∈I,m i*F N i)≤Cap:=by
    have hr:=Finset.sum_le_sum (fun i hi=>mul_le_mul' (le_rfl (a:=m i)) (actual_common_M21_truncated_split (B i) (J i) hfB (hW i hi) (hWL i hi) (hFin i hi) hh hT N))
    have hEq:(∑i∈I,m i*(2*(S₀*cost i+G N i)))=2*(S₀*(∑i∈I,m i*cost i)+(∑i∈I,m i*G N i)):=by
      simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    refine hr.trans ?_
    change (∑i∈I,m i*(2*(S₀*cost i+G N i)))≤Cap
    rw [hEq]
    exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hCost) (hNormal hn I m Q hs hSmall W hW hWL hf hfB hSupp B J hh hM hAngle N))
  have hGraphLim(i:κ):Tendsto (fun N=>H N i) atTop (𝓝 (V i)):=by
    have hLow:=actual_common_M21_lower_graph_limit (B i) (J i) hh hT
    have hβ(N:ℕ):β N∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 N,(shortDyadicFraction_le hh.1 N).trans hh.2⟩
    have hE(N:ℕ):(∫t,commonM21TruncatedGraph (J i) h (β N) t∂μ)=s • ((∫t,actualP31CommonGraph (J i) h t∂μ)-(∫t,actualP31CommonGraph (J i) (β N) t∂μ)):=by
      unfold commonM21TruncatedGraph
      rw [integral_smul,integral_sub (actual_P31_common_graph_log_integrable (B i) (J i) hh hT) (actual_P31_common_graph_log_integrable (B i) (J i) (hβ N) hT)]
    unfold H V
    simp_rw [hE]
    have hl:=((tendsto_const_nhds (x:=∫t,actualP31CommonGraph (J i) h t∂μ)).sub hLow).const_smul s
    simpa only [sub_zero,Function.comp_def] using ((roundH2Gradient (n:=n)).continuous.tendsto _).comp hl
  have hRowLim(i:κ)(hi:i∈I):Tendsto (fun N=>F N i) atTop (𝓝 (F₀ i)):=by
    obtain ⟨M₁,hM₁⟩:=(hW i hi).bdd
    let M₂:=max M₁ 1
    have hM₂:0<M₂:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact phase_weighted_gradient_cost_continuous hn pair p (hW i hi).meas hM₂
      (fun x hx=>⟨(hW i hi).pos x hx,(le_abs_self _).trans ((hM₁ x hx).trans (le_max_left _ _))⟩) (hGraphLim i)
  have hLim:Tendsto (fun N=>∑i∈I,m i*F N i) atTop (𝓝 (∑i∈I,m i*F₀ i)):=by
    exact tendsto_finsetSum _ (fun i hi=>ENNReal.Tendsto.const_mul (hRowLim i hi) (Or.inr (hm i hi)))
  have hB₀:(∑i∈I,m i*F₀ i)≤Cap:=le_of_tendsto hLim (Eventually.of_forall hBound)
  have hScale(i:κ):(∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i x),U i x⟫_ℝ)∂τ)=ENNReal.ofReal (s⁻¹^2)*F₀ i:=by
    unfold F₀
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hCoe:U i=s⁻¹ • V i:=by unfold U V;rw [map_smul,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
    have he:U i=ᵐ[round n]fun x=>s⁻¹ • V i x:=by rw [hCoe];exact Lp.coeFn_smul _ _
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le he] with x hx
    rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1;ring
  have hS:(∑i∈I,m i*(∫⁻x,ENNReal.ofReal (W i x*⟪A x (U i x),U i x⟫_ℝ)∂τ))=∑i∈I,m i*(ENNReal.ofReal (s⁻¹^2)*F₀ i):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hScale]
  rw [hS]
  have hE:(∑i∈I,m i*(ENNReal.ofReal (s⁻¹^2)*F₀ i))=ENNReal.ofReal (s⁻¹^2)*(∑i∈I,m i*F₀ i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi;ac_rfl
  rw [hE]
  exact mul_le_mul' le_rfl hB₀
end YauGap.Recovery
