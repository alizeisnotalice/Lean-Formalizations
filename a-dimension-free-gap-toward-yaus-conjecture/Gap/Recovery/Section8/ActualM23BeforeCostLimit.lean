module
public import Gap.Recovery.Section8.ActualM23GeneralGraph
public import Gap.Recovery.Section10.PhaseAnnulusGradientBorel
public import Gap.Recovery.Section10.PhaseWeightedGradientCostContinuous
public import Gap.Recovery.Section10.PhaseDyadicWedgeLiminf
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
set_option maxHeartbeats 3100000 in
theorem actual_M23_before_cost_limit (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)
    {h:ℝ}(hh:h∈Ioc 0 1){F:ℝ→Amb n→ℝ}(hF:Measurable (Function.uncurry F))(hFC:∀ᵐt∂logTime T,Charge (F t))
    {Z:ℝ→Amb n→Amb n}(hZ:Measurable (Function.uncurry Z))
    {K₁ K₂:ℝ≥0∞}
    (hBound:∀N:ℕ,let β:=shortDyadicFraction h N
      let H t:=gradS (fun y=>∫v in β*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y)
      (∫⁻t,∫⁻x,ENNReal.ofReal (F t x*⟪A x (H t x),H t x⟫_ℝ)∂weighted ρ∂logTime T)≤K₁ ∧
      (∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (H t x)‖^2)∂round n∂logTime T)≤K₂):
    let L t:=roundH2Gradient (J.graph B h t)
    (∫⁻t,∫⁻x,ENNReal.ofReal (F t x*⟪A x (L t x),L t x⟫_ℝ)∂weighted ρ∂logTime T)≤ENNReal.ofReal (s⁻¹^2)*K₁ ∧
    (∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (L t x)‖^2)∂round n∂logTime T)≤ENNReal.ofReal (s⁻¹^2)*K₂:=by
  intro L
  let τ:=weighted ρ
  let μ:=logTime T
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let β N:=shortDyadicFraction h N
  let H N t:=gradS (fun y=>∫v in β N*t..h*t,heatApply (kernel n) v (fun z=>ρ z*J.g t z) y)
  have hGi(t:ℝ):Integrable (J.g t) τ:=(J.annulus_input B t).1.integrable (by norm_num)
  have hG₂(t:ℝ):MemLp (fun z=>ρ z*J.g t z) 2 (round n):=J.round_charge_memLp B t
  choose U hU hUE using fun N:ℕ=>phase_annular_gradient_borel hn pair J.gm hGi hG₂ (fun t=>β N*t) (fun t=>h*t) (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  let C₀ (N:ℕ)(t:ℝ):=∫⁻x,ENNReal.ofReal (F t x*⟪A x (U N (t,x)),U N (t,x)⟫_ℝ)∂τ
  let D₀ (N:ℕ)(t:ℝ):=∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (U N (t,x))‖^2)∂round n
  have hCm(N:ℕ):Measurable (C₀ N):=by
    have he:Measurable (fun z:ℝ×Amb n=>A z.2 (U N z)):=(continuous_fst.clm_apply continuous_snd).measurable.comp ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk (hU N))
    exact ((hF.mul (he.inner (hU N))).ennreal_ofReal).lintegral_prod_right'
  have hDm(N:ℕ):Measurable (D₀ N):=by
    exact ((continuous_bivector continuous_fst continuous_snd).measurable.comp (hZ.prodMk (hU N))).norm.pow_const 2 |>.ennreal_ofReal |>.lintegral_prod_right'
  have hEqC(N:ℕ):∀ᵐt∂μ,C₀ N t=∫⁻x,ENNReal.ofReal (F t x*⟪A x (H N t x),H N t x⟫_ℝ)∂τ:=by
    filter_upwards [Comparison.ae_time T] with t ht
    apply lintegral_congr;intro x
    rw [hUE N t (mul_pos (shortDyadicFraction_pos hh.1 N) ht.1) (mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh.1 N) ht.1.le) x]
  have hEqD(N:ℕ):∀ᵐt∂μ,D₀ N t=∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (H N t x)‖^2)∂round n:=by
    filter_upwards [Comparison.ae_time T] with t ht
    apply lintegral_congr;intro x
    rw [hUE N t (mul_pos (shortDyadicFraction_pos hh.1 N) ht.1) (mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh.1 N) ht.1.le) x]
  have hC₀(N:ℕ):(∫⁻t,C₀ N t∂μ)≤K₁:=(lintegral_congr_ae (hEqC N)).le.trans (hBound N).1
  have hD₀(N:ℕ):(∫⁻t,D₀ N t∂μ)≤K₂:=(lintegral_congr_ae (hEqD N)).le.trans (hBound N).2
  let L₀ t:=roundH2Gradient (s • J.graph B h t)
  have hLimC:∀ᵐt∂μ,(∫⁻x,ENNReal.ofReal (F t x*⟪A x (L₀ t x),L₀ t x⟫_ℝ)∂τ)≤liminf (fun N=>C₀ N t) atTop:=by
    filter_upwards [Comparison.ae_time T,hFC,ae_all_iff.2 hEqC] with t ht hFc hCeq
    let f:=hG₂ t
    let u:=roundH2Gradient (roundPrimitiveGraphMap hn (mul_pos hh.1 ht.1).le (f.toLp _))
    have he:L₀ t=u:=by
      unfold L₀ M23GeneralSources.graph
      rw [smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
      congr 1
      let R:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg (f.toLp _)
      change R ⟨max 0 (h*t),le_max_left 0 (h*t)⟩=R ⟨h*t,(mul_pos hh.1 ht.1).le⟩
      exact congrArg R (NNReal.eq (max_eq_right (mul_pos hh.1 ht.1).le))
    rw [he]
    let a N:=β N*t
    have ha N:0<a N:=mul_pos (shortDyadicFraction_pos hh.1 N) ht.1
    have hal N:a N≤h*t:=mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh.1 N) ht.1.le
    let w N:=roundH2Gradient (roundPrimitiveGraphMap hn (mul_pos hh.1 ht.1).le (f.toLp _)-roundPrimitiveGraphMap hn (ha N).le (f.toLp _))
    have hw N:w N=ᵐ[round n] H N t:=roundPrimitiveGraphMap_gradient_difference hn (ha N) (hal N) f
    have hT:Tendsto a atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨by simpa only [a,β,zero_mul] using (shortDyadicFraction_tendsto h).mul_const t,Eventually.of_forall ha⟩
    have hU₀:Tendsto (fun N=>roundH2Gradient (roundPrimitiveGraphMap hn (ha N).le (f.toLp _))) atTop (𝓝 0):=by
      have hE: (fun N=>roundPrimitiveGraphMap hn (ha N).le (f.toLp _)) = fun N=>roundPrimitiveGraphMap hn (le_max_left 0 (a N)) (f.toLp _):=by
        funext N
        let R:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg (f.toLp _)
        change R ⟨a N,(ha N).le⟩=R ⟨max 0 (a N),le_max_left _ _⟩
        exact congrArg R (NNReal.eq (max_eq_right (ha N).le).symm)
      have hE':(fun N=>roundH2Gradient (roundPrimitiveGraphMap hn (ha N).le (f.toLp _)))=(fun N=>roundH2Gradient (roundPrimitiveGraphMap hn (le_max_left 0 (a N)) (f.toLp _))):=funext fun N=>congrArg (roundH2Gradient (n:=n)) (congrFun hE N)
      rw [hE']
      simpa only [Function.comp_def,map_zero] using ((roundH2Gradient (n:=n)).continuous.tendsto 0).comp ((roundPrimitiveGraphMap_initial hn (f.toLp _)).comp hT)
    have hwu:Tendsto w atTop (𝓝 u):=by
      have hew:w=fun N=>u-roundH2Gradient (roundPrimitiveGraphMap hn (ha N).le (f.toLp _)):=by funext N;unfold w;rw [map_sub]
      rw [hew];simpa only [sub_zero] using tendsto_const_nhds.sub hU₀
    obtain ⟨M₁,hM₁⟩:=hFc.bdd
    let M₂:=max M₁ 1
    have hM₂:0<M₂:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hL:=phase_weighted_gradient_cost_continuous hn pair p hFc.meas hM₂ (fun x hx=>⟨hFc.pos x hx,(le_abs_self _).trans ((hM₁ x hx).trans (le_max_left _ _))⟩) hwu
    have hCe(N:ℕ):C₀ N t=∫⁻x,ENNReal.ofReal (F t x*⟪A x (w N x),w N x⟫_ℝ)∂τ:=by
      rw [hCeq N];apply lintegral_congr_ae
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (hw N)] with x hx
      rw [hx]
    simp_rw [hCe]
    exact hL.liminf_eq.ge
  have hLimD:∀ᵐt∂μ,(∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (L₀ t x)‖^2)∂round n)≤liminf (fun N=>D₀ N t) atTop:=by
    filter_upwards [Comparison.ae_time T,ae_all_iff.2 hEqD] with t ht hDeq
    let f:=hG₂ t
    let u:=roundH2Gradient (roundPrimitiveGraphMap hn (mul_pos hh.1 ht.1).le (f.toLp _))
    have he:L₀ t=u:=by
      unfold L₀ M23GeneralSources.graph
      rw [smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
      congr 1
      let R:=fun q:NNReal=>roundPrimitiveGraphMap hn q.val_nonneg (f.toLp _)
      change R ⟨max 0 (h*t),le_max_left 0 (h*t)⟩=R ⟨h*t,(mul_pos hh.1 ht.1).le⟩
      exact congrArg R (NNReal.eq (max_eq_right (mul_pos hh.1 ht.1).le))
    rw [he]
    simp_rw [hDeq]
    exact phase_dyadic_wedge_liminf hn f (Measurable.of_uncurry_left hZ) hh.1 ht.1
  have hCL:(∫⁻t,∫⁻x,ENNReal.ofReal (F t x*⟪A x (L₀ t x),L₀ t x⟫_ℝ)∂τ∂μ)≤K₁:=by
    refine (lintegral_mono_ae hLimC).trans ((lintegral_liminf_le hCm).trans ?_)
    apply liminf_le_of_le
    · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall (f:=atTop) fun N:ℕ=>(show (⊥:ℝ≥0∞)≤(∫⁻t,C₀ N t∂μ) from bot_le))
    · intro a ha;obtain ⟨N,hN⟩:=ha.exists;exact hN.trans (hC₀ N)
  have hDL:(∫⁻t,∫⁻x,ENNReal.ofReal (‖bivector (Z t x) (L₀ t x)‖^2)∂round n∂μ)≤K₂:=by
    refine (lintegral_mono_ae hLimD).trans ((lintegral_liminf_le hDm).trans ?_)
    apply liminf_le_of_le
    · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall (f:=atTop) fun N:ℕ=>(show (⊥:ℝ≥0∞)≤(∫⁻t,D₀ N t∂μ) from bot_le))
    · intro a ha;obtain ⟨N,hN⟩:=ha.exists;exact hN.trans (hD₀ N)
  have hCoe(t:ℝ):L t=s⁻¹ • L₀ t:=by unfold L L₀;rw [map_smul,smul_smul,inv_mul_cancel₀ B.hs.ne',one_smul]
  have he(t:ℝ):L t=ᵐ[round n]fun x=>s⁻¹ • L₀ t x:=by rw [hCoe];exact Lp.coeFn_smul _ _
  constructor
  · refine le_trans ?_ (mul_le_mul' le_rfl hCL)
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    dsimp only
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (he t)] with x hx
    rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1;ring
  · refine le_trans ?_ (mul_le_mul' le_rfl hDL)
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    dsimp only
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [he t] with x hx
    rw [hx]
    simp only [bivector_norm_sq_gram,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),real_inner_smul_right,←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1;ring
end YauGap.Recovery
