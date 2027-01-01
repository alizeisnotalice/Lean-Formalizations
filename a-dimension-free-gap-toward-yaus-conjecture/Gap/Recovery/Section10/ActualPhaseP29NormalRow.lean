module
public import Gap.Recovery.Section10.ActualPhaseP29Average
public import Gap.Recovery.Section10.ActualPhaseAnnulusTraceWeightedUniform
public import Gap.Recovery.Section10.ActualPhaseP27Bracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
open ActualPhaseP18Data

set_option maxHeartbeats 3000000 in
theorem selected_actual_P29_normal_annulus_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ A>0,∃ U≥0,∃ C₀≥0,∃ H₀≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IW:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t b H:ℝ}(ht:t∈Ioc 0 T)(ht₁:t≤1)
      (hTU:2*t≤(P.Q i).U)
      (hsmall:((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1)
      (hb:b∈Ioc 0 H)(hH:H≤1)(hδH:δ≤H^(49/100:ℝ))(hSmall:2*A*H^(49/100:ℝ)≤1)
      (z:Amb (I k).dim→ℝ)(hz:Measurable z)(hzB:∀y,|z y|≤1),
      let n:=(I k).dim; let τ:=weighted (I k).ρ; let s:=r.s k; let V:=S.second.enlargedValue i t
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let N x:=∫ℓ in (b*t)/2..b*t,normalScoreVector n τ (I k).A g ℓ x
      let D:=ENNReal.ofReal U*(ENNReal.ofReal (s⁻¹)*p27ZL (P:=P) i t+
        ENNReal.ofReal (s⁻¹)*p27NL (P:=P) i t+
        ENNReal.ofReal (s*T)*p27YL (P:=P) i t+
        ENNReal.ofReal (H^(49/200:ℝ))*(S.p27FL i t+(3*S.wJets.formCost i t+2*S.second.formCost i t)+S.p27ML i t))
      (∫⁻x,ENNReal.ofReal (V x*roundBivectorStressQuad n (I k).A x (N x))∂τ)≤
        ENNReal.ofReal (C₀*s^2*b^(49/100:ℝ))*(D+ENNReal.ofReal H₀*(∫⁻x,ENNReal.ofReal (V x)∂τ)):=by
  obtain ⟨A,hA,U,hU,hRow⟩:=selected_actual_P27_uniform_row L j hj c hc hK
  obtain ⟨C₀,hC₀,hAnn⟩:=RecoveryRetainedSelection.sec10_phase_annulus_trace_weighted_uniform j hj c hc hK
  obtain ⟨M,hM,hHeat⟩:=selected_enlarged_real_heat_uniform L j hj c hc hK
  refine ⟨A,hA,U,hU,C₀,hC₀,4096*M,by positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IW IN δ C hδ S i hi t b H ht ht₁ hTU hsmall hb hH hδH hSmall z hz hzB n τ s V g N D
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hs:0<s:=r.scale_pos k
  have hδ₁:δ≤1:=hδH.trans (Real.rpow_le_one (hb.1.le.trans hb.2) hH (by norm_num))
  have hb₁:b∈Ioc 0 1:=⟨hb.1,hb.2.trans hH⟩
  have hVm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  have hVB:∀x,‖x‖=Real.sqrt n→V x∈Icc (0:ℝ) 2:=by
    intro x hx
    have hψ:=activationEnlargement_between K (P.ctx i t x)
    have hF:=(S.second.fields i hi).2.2.2.2.1 (t,x)
    change 0≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2∧activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2≤2
    exact ⟨add_nonneg hψ.1 (sq_nonneg _),by linarith only [hψ.2,(pow_le_one₀ hF.1 hF.2 : (S.second.F i (t,x))^2≤1)]⟩
  have hψV:∀x,‖x‖=Real.sqrt n→P.sec10Psi i t x≤V x:=by
    intro x hx
    change activationEnlargement K (P.ctx i t x)≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hCh:Comparison.Charge V:=⟨hVm,⟨2,fun x hx=>(abs_of_nonneg (hVB x hx).1).le.trans (hVB x hx).2⟩,fun x hx=>(hVB x hx).1⟩
  have hZ:=hAnn I r p L Nmin hJ P i hi t ht hTU hsmall b hb₁ z hz hzB V hVm 2 (by norm_num) (M*s) (by positivity)
    hVB hψV (hHeat I r p Nmin hJ P IN S hδ₁ i hi ht hb₁)
  refine hZ.trans ?_
  let F ℓ:=RoundNormal.angularI n hn (I k).ρ (I k).A ℓ (V∘radial n) (V∘radial n)
  let l:=b*t
  have hl:0<l:=mul_pos hb.1 ht.1
  have hAv:ENNReal.ofReal (2*(∫ℓ in l/2..l,F ℓ)/l)≤ENNReal.ofReal s*D:=by
    apply phase_annulus_average_bound hl hs
    · intro ℓ hℓ
      exact (actual_angles_le_scalar hn (p k) (I k).pair ((half_pos hl).trans hℓ.1) hCh hCh).1.1
    · intro ℓ hℓ
      have hβ:ℓ/t∈Ioc (0:ℝ) H:=⟨div_pos ((half_pos hl).trans hℓ.1) ht.1,
        (div_le_iff₀ ht.1).mpr (hℓ.2.trans (mul_le_mul_of_nonneg_right hb.2 ht.1.le))⟩
      have h:=hRow I r p Nmin hJ P IW IN hδ₁ S i hi ht ht₁ hβ hH hδH hSmall
      rw [div_mul_cancel₀ _ ht.1.ne'] at h
      exact h
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hVi:Integrable V τ:= (MemLp.of_bound hVm.aestronglyMeasurable 2
    ((I k).pair.2.2.1.2.1.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (hVB x hx).1];exact (hVB x hx).2) : MemLp V 2 τ).integrable (by norm_num)
  have hV₀:0≤ᵐ[τ] V:=(I k).pair.2.2.1.2.1.mono fun x hx=>(hVB x hx).1
  have hI₀:0≤2*(∫ℓ in l/2..l,F ℓ)/l:=by
    apply div_nonneg (mul_nonneg (by norm_num) ?_) hl.le
    rw [intervalIntegral.integral_of_le (by linarith only [hl])]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    exact (actual_angles_le_scalar hn (p k) (I k).pair ((half_pos hl).trans hℓ.1) hCh hCh).1.1
  change ENNReal.ofReal (C₀*s*b^(49/100:ℝ)*(2*(∫ℓ in l/2..l,F ℓ)/l+4096*(M*s)*(∫x,V x∂τ)))≤_
  have hI:=integral_nonneg_of_ae hV₀
  have hFac:0≤C₀*s*b^(49/100:ℝ):=mul_nonneg (mul_nonneg hC₀ hs.le) (Real.rpow_nonneg hb.1.le _)
  have hM₀:0≤4096*M:=by positivity
  have hMass:0≤4096*(M*s)*(∫x,V x∂τ):=mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hM.le hs.le)) hI
  rw [ENNReal.ofReal_mul hFac,ENNReal.ofReal_add hI₀ hMass,
    show 4096*(M*s)*(∫x,V x∂τ)=(s*(4096*M))*(∫x,V x∂τ) by ring,
    ENNReal.ofReal_mul (mul_nonneg hs.le hM₀),ENNReal.ofReal_mul hs.le,
    ofReal_integral_eq_lintegral_ofReal hVi hV₀]
  calc
    _ ≤ ENNReal.ofReal (C₀*s*b^(49/100:ℝ))*(ENNReal.ofReal s*D+
        (ENNReal.ofReal s*ENNReal.ofReal (4096*M))*(∫⁻x,ENNReal.ofReal (V x)∂τ)):=
      mul_le_mul' le_rfl (add_le_add hAv le_rfl)
    _ = _ := by
      rw [mul_assoc (ENNReal.ofReal s),←mul_add,←mul_assoc,←ENNReal.ofReal_mul hFac]
      congr 1
      ring
end YauGap.Recovery
