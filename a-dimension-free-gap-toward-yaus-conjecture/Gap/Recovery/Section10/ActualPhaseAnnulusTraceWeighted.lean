module
public import Gap.Recovery.Section10.ActualPhaseAnnulusTrace
public import Gap.Recovery.Section10.ActualPhaseAngleTimeKernel
public import Gap.Recovery.Section10.ActualPhaseTraceTimeIntegrable

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Interval Metric
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct

set_option maxHeartbeats 1500000 in
theorem actual_phase_trace_integrable_slice {n:ℕ}(hn:0<n)
    {ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    (ℓ:ℝ)(hℓ:0<ℓ)(x:Amb n)(W:Amb n→ℝ)(hW:Measurable W){M':ℝ}
      (hWB:∀y,‖y‖=Real.sqrt n→|W y|≤M'):
      Integrable (fun y=>kernel n ℓ x y*W y*roundNormalTraceAngle n A x y) (weighted ρ):=by
    let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
    have hKc:Continuous (kernel n ℓ x):=(kernel_slice hn hℓ x).continuous
    have hR0 : Continuous (Function.uncurry (roundNormalTraceAngle n A)) :=
      roundNormalTraceAngle_continuous pair.2.1.continuous
    have hRc:Continuous (roundNormalTraceAngle n A x):=by
      change Continuous (fun y:Amb n=>Function.uncurry (roundNormalTraceAngle n A) (x,y))
      apply hR0.comp
      exact continuous_const.prodMk continuous_id
    obtain ⟨D,hD⟩:=(isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn (hKc.mul hRc).continuousOn
    have hm:Measurable (fun y=>kernel n ℓ x y*W y*roundNormalTraceAngle n A x y):=
      (hKc.measurable.mul hW).mul hRc.measurable
    apply Integrable.of_bound hm.aestronglyMeasurable (D*M')
    filter_upwards [pair.2.2.1.2.1] with y hy
    rw [show kernel n ℓ x y*W y*roundNormalTraceAngle n A x y=
      (kernel n ℓ x y*roundNormalTraceAngle n A x y)*W y by ring,norm_mul,Real.norm_eq_abs (W y)]
    exact mul_le_mul (hD y (mem_sphere_zero_iff_norm.mpr hy)) (hWB y hy) (abs_nonneg _)
      ((norm_nonneg _).trans (hD y (mem_sphere_zero_iff_norm.mpr hy)))

namespace RecoveryRetainedSelection
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

set_option maxHeartbeats 2500000 in
/-- The actual normal-score dyadic annulus bound integrated against
the physical enlarged weak marker V, then converted to the transported
angle using its true short heat primitive. -/
theorem sec10_phase_annulus_trace_weighted (hj:j∈Finset.Icc 2 J)(hK:0<K):
    ∃ C≥0,∀i∈P.indices,∀t∈Ioc 0 T,2*t≤(P.Q i).U→
      ((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1→
      ∀h∈Ioc (0:ℝ) 1,∀ z:Amb (I k).dim→ℝ,Measurable z→(∀y,|z y|≤1)→
      ∀ V:Amb (I k).dim→ℝ,Measurable V→∀ M≥0,∀ B₀≥0,
      (∀x,‖x‖=Real.sqrt (I k).dim→V x∈Icc 0 M) →
      (∀x,‖x‖=Real.sqrt (I k).dim→P.sec10Psi i t x≤V x) →
      (∀ᵐx∂round (I k).dim,Endpoint.roundHeatPrimitive (I k).dim (h*t) ((I k).ρ*V) x≤B₀) →
      let n:=(I k).dim; let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let A:=(I k).A; let τ:=weighted (I k).ρ; let s:=r.s k
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let l:=h*t
      let N x:=∫ℓ in l/2..l,normalScoreVector n τ A g ℓ x
      (∫⁻x,ENNReal.ofReal (V x*roundBivectorStressQuad n A x (N x))∂τ)≤
        ENNReal.ofReal (C*s*h^(49/100:ℝ)*
          (2*(∫ℓ in l/2..l,RoundNormal.angularI n hn (I k).ρ A ℓ (V∘radial n) (V∘radial n))/l+
            4096*B₀*(∫x,V x∂τ))):=by
  obtain ⟨C,hC,hAnn⟩:=P.sec10_phase_annulus_trace hj hK
  refine ⟨C,hC,?_⟩
  intro i hi t ht hTU hsmall h hh z hz hzB V hV M hM B₀ hB₀ hVB hψV hVJ n hn A τ s g l N
  let pair:SmoothPair (I k).ρ A:=(I k).pair
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hs:0<s:=r.scale_pos k
  have hl:0<l:=mul_pos hh.1 ht.1
  have hle:l/2≤l:=by linarith
  have hψ:MemLp (P.sec10Psi i t) 2 τ:=MemLp.of_bound (P.sec10Psi_measurable i t).aestronglyMeasurable 1
    (Eventually.of_forall fun y=>by
      change |activationEnlargement K (P.ctx i t y)|≤1
      rw [abs_of_nonneg (activationEnlargement_between K _).1]
      exact (activationEnlargement_between K _).2)
  have hvw:MemLp V 2 τ:=MemLp.of_bound hV.aestronglyMeasurable M
    (pair.2.2.1.2.1.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (hVB x hx).1];exact (hVB x hx).2)
  have hvv:MemLp V 2 (round n):=MemLp.of_bound hV.aestronglyMeasurable M
    ((round_support n).mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (hVB x hx).1];exact (hVB x hx).2)
  let E (ℓ:ℝ)(x:Amb n):=∫y,kernel n ℓ x y*V y*roundNormalTraceAngle n A x y∂τ
  let J x:=V x*(∫ℓ in l/2..l,E ℓ x)
  obtain ⟨hJi,hJe⟩:=actual_phase_angle_time_kernel hn pair hV hl hM hVB
  have hJ₀:0≤ᵐ[τ] J:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    apply mul_nonneg (hVB x hx).1
    rw [intervalIntegral.integral_of_le hle]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ((half_pos hl).trans hℓ.1) hx hy).le (hVB y hy).1)
      (actual_phase_trace_angle_range hn pair hx hy).1
  have hBound:∀ᵐx∂τ,V x*roundBivectorStressQuad n A x (N x)≤(C*s*h^(49/100:ℝ)/l)*J x:=by
    filter_upwards [pair.2.2.1.2.1] with x hx
    have hA:=hAnn i hi t ht hTU hsmall h hh x hx z hz hzB
    let Q ℓ:=∫y,kernel n ℓ x y*P.sec10Psi i t y*roundNormalTraceAngle n A x y∂τ
    have hQi:=actual_phase_trace_integrable_time hn pair (x:=x) (half_pos hl) hle hψ
    have hEi:=actual_phase_trace_integrable_time hn pair (x:=x) (half_pos hl) hle hvw
    have hLE:(∫ℓ in l/2..l,Q ℓ)≤∫ℓ in l/2..l,E ℓ x:=by
      apply intervalIntegral.integral_mono_on hle hQi hEi
      intro ℓ hℓ
      have hℓp:0<ℓ:=(half_pos hl).trans_le hℓ.1
      apply integral_mono_ae (actual_phase_trace_integrable_slice hn pair ℓ hℓp x (P.sec10Psi i t) (P.sec10Psi_measurable i t)
        (fun y _=>by change |activationEnlargement K (P.ctx i t y)|≤1
                     rw [abs_of_nonneg (activationEnlargement_between K _).1];exact (activationEnlargement_between K _).2))
        (actual_phase_trace_integrable_slice hn pair ℓ hℓp x V hV (fun y hy=>(abs_of_nonneg (hVB y hy).1).le.trans (hVB y hy).2))
      filter_upwards [pair.2.2.1.2.1] with y hy
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hψV y hy)
        (kernel_positive hn hℓp hx hy).le) (actual_phase_trace_angle_range hn pair hx hy).1
    have hA' := hA.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLE hl.le)
      (mul_nonneg (mul_nonneg hC hs.le) (Real.rpow_nonneg hh.1.le _)))
    exact (mul_le_mul_of_nonneg_left hA' (hVB x hx).1).trans_eq (by unfold J; ring)
  have hFac:0≤C*s*h^(49/100:ℝ)/l:=div_nonneg (mul_nonneg (mul_nonneg hC hs.le)
    (Real.rpow_nonneg hh.1.le _)) hl.le
  refine (lintegral_mono_ae (hBound.mono fun x hx=>ENNReal.ofReal_le_ofReal hx)).trans ?_
  have hJi':Integrable (fun x=>(C*s*h^(49/100:ℝ)/l)*J x) τ:=hJi.const_mul _
  rw [←ofReal_integral_eq_lintegral_ofReal hJi' (hJ₀.mono fun x hx=>mul_nonneg hFac hx),integral_const_mul,hJe]
  have hAng:=actual_phase_weak_bivector_angle hn pair (p k) hvv hV hl hM hB₀ hVB hVJ
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hAng hFac).trans_eq ?_
  change _ = C*s*h^(49/100:ℝ)*(2*(∫t in l/2..l,RoundNormal.angularI n hn (I k).ρ A t (V∘radial n) (V∘radial n))/l+4096*B₀*(∫x,V x∂weighted (I k).ρ))
  field_simp [hl.ne'] <;> rfl

end RecoveryRetainedSelection
end YauGap.Recovery
