module
public import Gap.Recovery.ActualPhaseP31CommonTransport
public import Gap.Recovery.ActualPhaseP31AnnulusTraceTime
public import Gap.Recovery.Section10.PhaseDyadicAnnulus
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 2000000 in
theorem common_M21_unscaled_transport {f:ℝ→ℝ}(B:Transport.Range S c C T)
    (J:ActualP31CommonJet B f)(hfB:∀v,|f v|≤1){W:Amb n→ℝ}(hW:Charge W)
    (hWL:W=ᵐ[weighted ρ] S.weight)
    (hFin:sourceCost S T (actualP31CommonDerivative J)≠⊤)
    {h:ℝ}(hh:h∈Ioc 0 1)(N:ℕ):
    (∫⁻ t,∫⁻ x,ENNReal.ofReal (W x*‖∫l in shortDyadicFraction h N*t..h*t,
      fixedSpaceHeat n l (killingCurrent (weakChargeCurrent ρ A (J.grad t))) x‖^2)∂weighted ρ∂logTime T)≤
      ENNReal.ofReal (s^2)*ENNReal.ofReal (transportConstant C*h^(2*Comparison.gainExponent))*
        sourceCost S T (actualP31CommonDerivative J):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let Y:=actualP31CommonDerivative J
  let a t:=shortDyadicFraction h N*t
  have hs:=B.hs
  have hC:=actual_common_P31_derivative_cost B hfB J
  have ha(t:ℝ)(ht:t∈Ioc 0 T):0<a t∧a t≤h*t:=
    ⟨mul_pos (shortDyadicFraction_pos hh.1 N) ht.1,mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh.1 N) ht.1.le⟩
  have hBound:=actual_M20_before_annulus_trace B hh hC.1 hC.2.1 hFin a ha
  let Z t x:=∫l in a t..h*t,∫y,kernel n l x y•Y t y∂τ
  have hWlaw:S.law=τ.withDensity (fun x=>ENNReal.ofReal (W x)):=
    (withDensity_congr_ae (hWL.mono fun _ hx=>congrArg ENNReal.ofReal hx)).symm
  have hEq(t:ℝ)(x:Amb n):(∫l in a t..h*t,fixedSpaceHeat n l (killingCurrent (weakChargeCurrent ρ A (J.grad t))) x)=Z t x:=by
    unfold Z
    apply intervalIntegral.integral_congr
    intro l hl
    dsimp only
    rw [phase_weighted_integral_smul pair]
    unfold fixedSpaceHeat killingCurrent weakChargeCurrent
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change kernel n l x y•sphereBivectorCLM n y (ρ y•A y (J.grad t y))=
      ρ y•(kernel n l x y•sphereBivectorCLM n y (A y (J.grad t y)))
    rw [map_smul,smul_comm]
  have hZm(t:ℝ):Measurable (Z t):=by
    let Yt:=Y t
    have hA:Continuous (fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)):=bivec_map_continuous pair.2.1.continuous
    let arg(x:Amb n):Amb n×Amb n:=(x,J.grad t x)
    have harg:Measurable arg:=measurable_id.prodMk (Measurable.of_uncurry_left J.measurable_grad)
    have hYm:Measurable Yt:=by
      unfold Yt Y actualP31CommonDerivative
      change Measurable ((fun q:Amb n×Amb n=>sphereBivectorCLM n q.1 (A q.1 q.2)) ∘ arg)
      exact hA.measurable.comp harg
    let F (q:(Amb n×ℝ)×Amb n):RoundBivector n:=kernel n q.1.2 q.1.1 q.2•Yt q.2
    let karg (q:(Amb n×ℝ)×Amb n):ℝ×(Amb n×Amb n):=(q.1.2,q.1.1,q.2)
    have hka:Measurable karg:=measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
    have hKm:Measurable (fun q:(Amb n×ℝ)×Amb n=>kernel n q.1.2 q.1.1 q.2):=(measurable_round_kernel n).comp hka
    have hFm:Measurable F:=hKm.smul (hYm.comp measurable_snd)
    let G(q:Amb n×ℝ):RoundBivector n:=∫y,F (q,y)∂τ
    have hGm:Measurable G:=(hFm.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
    let μ₁:=volume.restrict (Ioc (a t) (h*t))
    let μ₂:=volume.restrict (Ioc (h*t) (a t))
    let _ : IsFiniteMeasure μ₁:=Real.isFiniteMeasure_restrict_Ioc _ _
    let _ : IsFiniteMeasure μ₂:=Real.isFiniteMeasure_restrict_Ioc _ _
    have h1:Measurable (fun x=>∫l,G (x,l)∂μ₁):=(hGm.stronglyMeasurable.integral_prod_right' (ν:=μ₁)).measurable
    have h2:Measurable (fun x=>∫l,G (x,l)∂μ₂):=(hGm.stronglyMeasurable.integral_prod_right' (ν:=μ₂)).measurable
    exact h1.sub h2
  have hRewrite:(∫⁻ t,∫⁻ x,ENNReal.ofReal (W x*‖∫l in shortDyadicFraction h N*t..h*t,
      fixedSpaceHeat n l (killingCurrent (weakChargeCurrent ρ A (J.grad t))) x‖^2)∂τ∂logTime T)=
      ENNReal.ofReal (s^2)*(∫⁻ t,∫⁻ x,‖s⁻¹ • Z t x‖ₑ^2∂S.law∂logTime T):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    have hm : Measurable (fun x=>‖s⁻¹ • Z t x‖ₑ^2):=by
      have he:Measurable (fun x=>s⁻¹ • Z t x):=(hZm t).const_smul s⁻¹
      exact he.eNorm.pow_const 2
    rw [hWlaw,lintegral_withDensity_eq_lintegral_mul _ (hW.meas.ennreal_ofReal) hm,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [pair.2.2.1.2.1] with x hx
    rw [hEq]
    change _ = ENNReal.ofReal (s^2)*(ENNReal.ofReal (W x)*‖s⁻¹ • Z t x‖ₑ^2)
    rw [←ofReal_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ←ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg _)),
      ←ENNReal.ofReal_mul ((hW.pos x hx)),←ENNReal.ofReal_mul (sq_nonneg s)]
    congr 1
    field_simp [hs.ne']
  rw [hRewrite]
  exact (mul_le_mul' le_rfl hBound).trans_eq (by rw [mul_assoc])
end YauGap.Recovery
