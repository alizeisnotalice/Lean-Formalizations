module
public import R532.ActualAdjointOperators
public import R532.ActualDyadicCriticalCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- The input restricted adjoint estimate, exactly at the stipulated
second endpoint p₀′; this is one of the explicitly stated hypotheses
of the original abstract summation theorem. -/
def ActualEndpointAdjointBound (B:ActualL2Operator)(N s s₁ p₁ v₁ C:ℝ):Prop:=
  ∀ E (hE:MeasurableSet E)(hV0:volume E≠0)(hV:volume E≠⊤) h (hh:ActualSupportedTest E h),
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    eLpNorm' (actualAdjointScale B N s s₁ u:ℝ→ℂ) p₁ volume≤
      ENNReal.ofReal (C*(volume E).toReal^v₁)

theorem actualSupportedTest_Lp_zero {E:Set ℝ}{h:ℝ→ℂ}(hh:ActualSupportedTest E h)
    (hE:MeasurableSet E)(hV:volume E=0):
    (actualSupportedTest_memLp hh hE (by rw[hV];exact ENNReal.zero_ne_top)).toLp h=0:=by
  let hf:=actualSupportedTest_memLp hh hE (by rw[hV];exact ENNReal.zero_ne_top)
  apply Lp.ext
  have hOff:∀ᵐ x:ℝ ∂volume,x∉E:=ae_iff.2 (by simpa only [not_not,Set.ofPred_mem_eq] using hV)
  filter_upwards [hf.coeFn_toLp,hOff,Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)] with x hx hE' hz
  rw [hx,hz,hh.2.2 x hE'];rfl

theorem actualEndpointAdjoint_upper_mass
    (B:ActualL2Operator){N s s₁ p₁ v₁ C L:ℝ}
    (hp₁:0<p₁)(hv₁:0≤v₁)(hC:0≤C)(hL:0<L)
    (H:ActualEndpointAdjointBound B N s s₁ p₁ v₁ C)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(hVol:volume E≤ENNReal.ofReal L)
    (h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    eLpNorm' (actualAdjointScale B N s s₁ u:ℝ→ℂ) p₁ volume≤ENNReal.ofReal (C*L^v₁):=by
  intro u
  by_cases h0:volume E=0
  · have hu:u=0:=actualSupportedTest_Lp_zero hh hE h0
    have hz:actualAdjointScale B N s s₁ u=0:=by rw [hu];simp [actualAdjointScale]
    rw [hz,eLpNorm'_congr_ae (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)),eLpNorm'_zero hp₁]
    exact bot_le
  · have H₁:=H E hE h0 hV h hh
    refine H₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol).trans_eq (ENNReal.toReal_ofReal hL.le)) hv₁

/-- Interpolation of the genuine selected-time TT-star estimate and
the stated input endpoint for these same actual Hilbert adjoints. -/
theorem actualAdjoint_full_bound
    (B:ActualL2Operator){T:ℝ→ℝ}(hT:Measurable T)
    {a c C N rho M p p₁ θ s s₀ s₁ v₁ C₁ L:ℝ}
    (hN:0<N)(hρ:0<rho)(hM:0≤M)(hp:0<p)(hp₁:0<p₁)(hθ:0<θ)(hθ1:θ<1)
    (hpRel:p⁻¹=θ/2+(1-θ)/p₁)(hs:s=θ*s₀+(1-θ)*s₁)(hv₁:0≤v₁)(hC₁:0≤C₁)(hL:0<L)
    (K:ℝ→ℝ→ℂ)(hKernel:∀x y,x≠y→‖K x y‖≤M*actualQuadraticEnvelope T a c C N rho x y)
    (hRep:ActualTTstarRepresentation B N s s₀ K)
    (hEnd:ActualEndpointAdjointBound B N s s₁ p₁ v₁ C₁)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(hVol:volume E≤ENNReal.ofReal L)
    (h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    eLpNorm' (B.adjoint u:ℝ→ℂ) p volume≤ENNReal.ofReal
      ((Real.sqrt (M*(3+actualRemainderConstant rho)))^θ*C₁^(1-θ)*L^(θ*3/4+(1-θ)*v₁)):=by
  intro u
  let f:=B.adjoint u
  let g:=actualAdjointScale B N s s₀ u
  have hEq:(∫z,‖g z‖^2)=∫x in E,∫y in E,actualTTstarPair K h x y:=
    (actualL2_integral_inner g).trans (hRep E hE hV h hh)
  have h₀:=actualTTstar_full hT hN hρ hL hM E hE hVol K
    (fun x _ y _ hxy=>hKernel x y hxy) hh (Lp.memLp g) hEq
  rw [actualTTstar_norm_eq] at h₀
  have h₁:=actualEndpointAdjoint_upper_mass B hp₁ hv₁ hC₁ hL hEnd E hE hV hVol h hh
  dsimp only at h₁
  rw [actualTTstar_norm_eq] at h₁
  have hz:=actualNorm_scaled_interpolation volume (Lp.aestronglyMeasurable f)
    hp hp₁ hθ hθ1 hpRel hN hL (Real.sqrt_nonneg _) hC₁ (show 0≤(1:ℝ) by norm_num) hs
    (by simpa only [mul_one] using h₀) h₁
  simpa only [Real.one_rpow,mul_one,show θ*(3/4:ℝ)=θ*3/4 by ring] using hz

/-- The same interpolation after the measurable deletions. Every
surviving row uses the actual time kernel, never an independent
selection at each annulus. -/
theorem actualAdjoint_survivor_bound
    (B:ActualL2Operator){T:ℝ→ℝ}(hT:Measurable T)
    {a c C N rho M p p₁ θ s s₀ s₁ v₁ C₁ L δ:ℝ}
    (ha:0<a)(hc:0<c)(hC:0<C)(hN:0<N)(hρ:0<rho)(hM:0≤M)(hp:0<p)(hp₁:0<p₁)(hθ:0<θ)(hθ1:θ<1)
    (hpRel:p⁻¹=θ/2+(1-θ)/p₁)(hs:s=θ*s₀+(1-θ)*s₁)(hv₁:0≤v₁)(hC₁:0≤C₁)(hL:0<L)(hδ:0<δ)(hδ1:δ<1/8)
    (K:ℝ→ℝ→ℂ)(hKernel:∀x y,x≠y→‖K x y‖≤M*actualQuadraticEnvelope T a c C N rho x y)
    (hRep:ActualTTstarRepresentation B N s s₀ K)
    (hEnd:ActualEndpointAdjointBound B N s s₁ p₁ v₁ C₁)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(hVol:volume E≤ENNReal.ofReal L)
    (hRow:∀x∈E,volume {y|y∈E∧c*δ*(L*a)≤|T y-T x|∧|T y-T x|≤C*δ⁻¹*(L*a)}≤ENNReal.ofReal (δ*L))
    (h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    eLpNorm' (B.adjoint u:ℝ→ℂ) p volume≤ENNReal.ofReal
      ((Real.sqrt (M*(9+actualRemainderConstant rho)))^θ*C₁^(1-θ)*L^(θ*3/4+(1-θ)*v₁)*
        (δ^(1/4:ℝ)+(min (N*L) ((N*L)⁻¹))^(1/4:ℝ))^θ):=by
  intro u
  let f:=B.adjoint u
  let g:=actualAdjointScale B N s s₀ u
  have hEq:(∫z,‖g z‖^2)=∫x in E,∫y in E,actualTTstarPair K h x y:=
    (actualL2_integral_inner g).trans (hRep E hE hV h hh)
  have h₀:=actualTTstar_survivor hT ha hc hC hN hρ hL hδ hδ1 hM E hE hVol K
    (fun x _ y _ hxy=>hKernel x y hxy) hRow hh (Lp.memLp g) hEq
  rw [actualTTstar_norm_eq] at h₀
  have h₁:=actualEndpointAdjoint_upper_mass B hp₁ hv₁ hC₁ hL hEnd E hE hV hVol h hh
  dsimp only at h₁
  rw [actualTTstar_norm_eq] at h₁
  have hd:0≤δ^(1/4:ℝ)+(min (N*L) ((N*L)⁻¹))^(1/4:ℝ):=
    add_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (actualScaleMin_nonneg (mul_pos hN hL)) _)
  have hz:=actualNorm_scaled_interpolation volume (Lp.aestronglyMeasurable f)
    hp hp₁ hθ hθ1 hpRel hN hL (Real.sqrt_nonneg _) hC₁ hd hs h₀ h₁
  simpa only [show θ*(3/4:ℝ)=θ*3/4 by ring] using hz

end
end R532
