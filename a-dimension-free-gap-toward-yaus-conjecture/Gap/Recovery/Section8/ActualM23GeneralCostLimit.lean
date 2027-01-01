module
public import Gap.Recovery.Section8.ActualM23GeneralGraphLimit
public import Gap.Recovery.Section8.ActualM23GeneralGradientIntegral
public import Gap.Recovery.Section10.PhaseLpLiminfCost
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 2600000 in
theorem actual_M23_general_cost_limit (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    (hT:T≤1){h:ℝ}(hh:h∈Ioc 0 1){F:Amb n→ℝ}(hF:Charge F){Z:Amb n→Amb n}(hZ:AEMeasurable Z (round n))
    {K₁ K₂:ℝ≥0∞}
    (hBound:∀N:ℕ,let β:=shortDyadicFraction h N
      let H:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h β t∂logTime T)
      (∫⁻x,ENNReal.ofReal (F x*⟪A x (H x),H x⟫_ℝ)∂weighted ρ)≤K₁ ∧
      (∫⁻x,ENNReal.ofReal (‖bivector (Z x) (H x)‖^2)∂round n)≤K₂):
    let L:=roundH2Gradient (∫t,J.graph B h t∂logTime T)
    (∫⁻x,ENNReal.ofReal (F x*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)≤ENNReal.ofReal (s⁻¹^2)*K₁ ∧
    (∫⁻x,ENNReal.ofReal (‖bivector (Z x) (L x)‖^2)∂round n)≤ENNReal.ofReal (s⁻¹^2)*K₂:=by
  intro L
  let μ:=logTime T
  let β N:=shortDyadicFraction h N
  let H N:=roundH2Gradient (∫t,M23GeneralTruncatedGraph B J h (β N) t∂μ)
  let V:=roundH2Gradient (s • (∫t,J.graph B h t∂μ))
  have hGraph:Tendsto H atTop (𝓝 V):=by
    have hLow:=actual_M23_general_lower_graph_limit B J hh hT
    have hβ(N:ℕ):β N∈Ioc (0:ℝ) 1:=⟨shortDyadicFraction_pos hh.1 N,(shortDyadicFraction_le hh.1 N).trans hh.2⟩
    have hE(N:ℕ):(∫t,M23GeneralTruncatedGraph B J h (β N) t∂μ)=s • ((∫t,J.graph B h t∂μ)-(∫t,J.graph B (β N) t∂μ)):=by
      unfold M23GeneralTruncatedGraph
      rw [integral_smul,integral_sub (J.graph_integrable B hh hT) (J.graph_integrable B (hβ N) hT)]
    unfold H V
    simp_rw [hE]
    have hl:=((tendsto_const_nhds (x:=∫t,J.graph B h t∂μ)).sub hLow).const_smul s
    simpa only [sub_zero,Function.comp_def] using ((roundH2Gradient (n:=n)).continuous.tendsto _).comp hl
  obtain ⟨M₁,hM₁⟩:=hF.bdd
  let M₂:=max M₁ 1
  have hM₂:0<M₂:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL₁:=phase_weighted_gradient_cost_continuous hn pair p hF.meas hM₂
      (fun x hx=>⟨hF.pos x hx,(le_abs_self _).trans ((hM₁ x hx).trans (le_max_left _ _))⟩) hGraph
  have h₁:(∫⁻x,ENNReal.ofReal (F x*⟪A x (V x),V x⟫_ℝ)∂weighted ρ)≤K₁:=le_of_tendsto hL₁ (Eventually.of_forall fun N=>(hBound N).1)
  let q (x:Amb n)(v:Amb n):ℝ≥0∞:=ENNReal.ofReal (‖bivector (Z x) v‖^2)
  have hq:∀x,Continuous (q x):=fun x=>ENNReal.continuous_ofReal.comp ((continuous_bivector continuous_const continuous_id).norm.pow 2)
  have hm(N:ℕ):AEMeasurable (fun x=>q x (H N x)) (round n):=by
    have hwₘ:AEMeasurable (fun x=>H N x) (round n):=(Lp.aestronglyMeasurable (H N)).aemeasurable
    unfold q
    simp_rw [bivector_norm_sq_gram]
    exact (((hZ.norm.pow_const 2).mul (hwₘ.norm.pow_const 2)).sub ((hZ.inner hwₘ).pow_const 2)).ennreal_ofReal
  have hW:=phase_lp_liminf_cost hGraph hq hm
  have h₂:(∫⁻x,q x (V x)∂round n)≤K₂:=by
    refine hW.trans ?_
    apply liminf_le_of_le
    · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall (f:=atTop) fun N:ℕ=>(show (⊥:ℝ≥0∞)≤(∫⁻x,q x (H N x)∂round n) from bot_le))
    · intro a ha
      obtain ⟨N,hN⟩:=ha.exists
      exact hN.trans (hBound N).2
  have hCoe:L=s⁻¹ • V:=by unfold L V;rw [map_smul,smul_smul,inv_mul_cancel₀ B.hs.ne',one_smul]
  have he:L=ᵐ[round n]fun x=>s⁻¹ • V x:=by rw [hCoe];exact Lp.coeFn_smul _ _
  constructor
  · have hEq:(∫⁻x,ENNReal.ofReal (F x*⟪A x (L x),L x⟫_ℝ)∂weighted ρ)=ENNReal.ofReal (s⁻¹^2)*(∫⁻x,ENNReal.ofReal (F x*⟪A x (V x),V x⟫_ℝ)∂weighted ρ):=by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le he] with x hx
      rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1;ring
    rw [hEq]; exact mul_le_mul' le_rfl h₁
  · have hEq:(∫⁻x,ENNReal.ofReal (‖bivector (Z x) (L x)‖^2)∂round n)=ENNReal.ofReal (s⁻¹^2)*(∫⁻x,q x (V x)∂round n):=by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
      unfold q
      simp only [bivector_norm_sq_gram,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1;ring
    rw [hEq];exact mul_le_mul' le_rfl h₂
end YauGap.Recovery
