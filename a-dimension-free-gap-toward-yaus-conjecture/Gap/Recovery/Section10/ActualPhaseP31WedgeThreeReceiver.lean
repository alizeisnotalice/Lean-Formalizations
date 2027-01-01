module
public import Gap.Recovery.Section10.ActualPhaseP31ThreeWedge
public import Gap.Recovery.Section10.ActualPhaseP31FixedWedgeAngularBudget
public import Gap.Recovery.WeakDetectorFieldNorm
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

def phaseP31WedgeMarker (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(q:Fin 3)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  if q=0 then S.second.G i (t,x) else if q=1 then roundH2Gradient (P.O.signedDomain ℓ i) x else roundH2Gradient (P.O.tailDomain ℓ i) x

theorem phaseP31WedgeMarker_measurable (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(q:Fin 3)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (phaseP31WedgeMarker S ℓ q i)):=by
  change Measurable (fun z:ℝ×Amb (I k).dim=>phaseP31WedgeMarker S ℓ q i z.1 z.2)
  fin_cases q
  · simpa [phaseP31WedgeMarker] using (S.second.fields i hi).2.1
  · simpa [phaseP31WedgeMarker,Function.comp_def] using
      (Lp.stronglyMeasurable (roundH2Gradient (P.O.signedDomain ℓ i))).measurable.comp (measurable_snd (α:=ℝ))
  · simpa [phaseP31WedgeMarker,Function.comp_def] using
      (Lp.stronglyMeasurable (roundH2Gradient (P.O.tailDomain ℓ i))).measurable.comp (measurable_snd (α:=ℝ))

theorem phaseP31WedgeMarker_tangent (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(q:Fin 3)(i:ℕ)(hi:i∈P.indices):
    ∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪phaseP31WedgeMarker S ℓ q i t x,x⟫_ℝ=0:=by
  have hn:0<(I k).dim:=zero_lt_two.trans_le (I k).dim_ge
  filter_upwards [] with t
  fin_cases q
  · have hTan:=roundH2_gradient_tangent_ae hn (S.second.domain i t)
    have hG:⇑(roundH2Gradient (S.second.domain i t))=ᵐ[round (I k).dim] fun x=>S.second.G i (t,x):=
      (S.second.fields i hi).2.2.2.2.2.2.2 t |>.2.1
    filter_upwards [hTan,hG] with x hx he
    simpa [phaseP31WedgeMarker,←he] using hx
  · simpa [phaseP31WedgeMarker] using roundH2_gradient_tangent_ae hn (P.O.signedDomain ℓ i)
  · simpa [phaseP31WedgeMarker] using roundH2_gradient_tangent_ae hn (P.O.tailDomain ℓ i)

set_option maxHeartbeats 2200000 in
theorem actual_P31_three_marker_projection_to_angle
    (S:ActualPhaseP18Data P δ C hδ)(ℓ:ℕ)(hK:0<K)(hj:j∈Finset.Icc 2 J)
    (W:ℕ→Amb (I k).dim→ℝ)(hW:∀i∈P.indices,Charge (W i))
    (hWL:∀i∈P.indices,W i=ᵐ[weighted (I k).ρ](P.Q i).weight)
    (hLaw:∀i∈P.indices,raw ((I k).ρ*W i)=(P.Q i).law)
    (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    {K₀ K₁:ℝ}(hK₀:0≤K₀)(hK₁:0≤K₁)
    (hProj:∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A
        (W i*actualPhaseCenterBump (P.Q i) t) x (phaseP31WedgeMarker S ℓ q i t x))∂round (I k).dim)≤ENNReal.ofReal K₀)
    (hGrad:ENNReal.ofReal (r.s k)*recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ 0 i t x‖^2)∂round (I k).dim)≤ENNReal.ofReal K₁)
    (hFixed:∀q:Fin 3,q≠0→ENNReal.ofReal (r.s k)*(∑i∈P.indices,P.list.weight i*
      (∫⁻x,ENNReal.ofReal (‖phaseP31WedgeMarker S ℓ q i 0 x‖^2)∂round (I k).dim))≤ENNReal.ofReal K₁):
    let M:=(2*K₀+3072*restrictedCoeff 1 64*(1+residence (1/256) 64)*K₁)/(c j*(3/16:ℝ)^4)
    0≤M∧∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (phaseP31WedgeMarker S ℓ q i t x))∂round (I k).dim)≤ENNReal.ofReal M:=by
  intro M
  have hd:0<c j*(3/16:ℝ)^4:=mul_pos (hc j) (by norm_num)
  have hRes:=residence_nonneg (by norm_num:0<(1/256:ℝ)) (by norm_num:(1/256:ℝ)≤64)
  have hR:0≤3072*restrictedCoeff 1 64:=by unfold restrictedCoeff;positivity
  refine ⟨div_nonneg (add_nonneg (mul_nonneg (by norm_num) hK₀) (mul_nonneg (mul_nonneg hR (by positivity)) hK₁)) hd.le,?_⟩
  intro q β hβ
  fin_cases q
  · have he:=phase_P31_dynamic_wedge_budget P hK hj W hW hWL hLaw Bwide
      (phaseP31WedgeMarker S ℓ 0) (phaseP31WedgeMarker_measurable S ℓ 0)
      (phaseP31WedgeMarker_tangent S ℓ 0) hK₀ hK₁ (hProj 0) hGrad β hβ
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ hd.le
    have e:=mul_nonneg (mul_nonneg hR hRes) hK₁
    nlinarith only [e]
  · let V i x:=roundH2Gradient (P.O.signedDomain ℓ i) x
    have hV:∀i∈P.indices,Measurable (V i):=fun i _=>(Lp.stronglyMeasurable (roundH2Gradient (P.O.signedDomain ℓ i))).measurable
    have hTan:∀i∈P.indices,∀ᵐx∂round (I k).dim,⟪V i x,x⟫_ℝ=0:=fun i _=>roundH2_gradient_tangent_ae (zero_lt_two.trans_le (I k).dim_ge) _
    have hPr:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A
        (W i*actualPhaseCenterBump (P.Q i) t) x (V i x))∂round (I k).dim)≤ENNReal.ofReal K₀:=by
      simpa [phaseP31WedgeMarker,V] using hProj 1
    have hG:ENNReal.ofReal (r.s k)*(∑i∈P.indices,P.list.weight i*(∫⁻x,ENNReal.ofReal (‖V i x‖^2)∂round (I k).dim))≤ENNReal.ofReal K₁:=by
      simpa [phaseP31WedgeMarker,V] using hFixed 1 (by decide)
    have he:=phase_P31_fixed_wedge_budget P hK hj W hW hWL hLaw Bwide V hV hTan hK₀ hK₁ hPr hG β hβ
    refine (show recoveryBracket P.indices P.list.weight T _≤_ by simpa [phaseP31WedgeMarker,V] using he).trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ hd.le
    rw [one_div]
    nlinarith only [mul_nonneg hR hK₁]
  · let V i x:=roundH2Gradient (P.O.tailDomain ℓ i) x
    have hV:∀i∈P.indices,Measurable (V i):=fun i _=>(Lp.stronglyMeasurable (roundH2Gradient (P.O.tailDomain ℓ i))).measurable
    have hTan:∀i∈P.indices,∀ᵐx∂round (I k).dim,⟪V i x,x⟫_ℝ=0:=fun i _=>roundH2_gradient_tangent_ae (zero_lt_two.trans_le (I k).dim_ge) _
    have hPr:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A
        (W i*actualPhaseCenterBump (P.Q i) t) x (V i x))∂round (I k).dim)≤ENNReal.ofReal K₀:=by
      simpa [phaseP31WedgeMarker,V] using hProj 2
    have hG:ENNReal.ofReal (r.s k)*(∑i∈P.indices,P.list.weight i*(∫⁻x,ENNReal.ofReal (‖V i x‖^2)∂round (I k).dim))≤ENNReal.ofReal K₁:=by
      simpa [phaseP31WedgeMarker,V] using hFixed 2 (by decide)
    have he:=phase_P31_fixed_wedge_budget P hK hj W hW hWL hLaw Bwide V hV hTan hK₀ hK₁ hPr hG β hβ
    refine (show recoveryBracket P.indices P.list.weight T _≤_ by simpa [phaseP31WedgeMarker,V] using he).trans (ENNReal.ofReal_le_ofReal ?_)
    apply div_le_div_of_nonneg_right _ hd.le
    rw [one_div]
    nlinarith only [mul_nonneg hR hK₁]
end YauGap.Recovery
