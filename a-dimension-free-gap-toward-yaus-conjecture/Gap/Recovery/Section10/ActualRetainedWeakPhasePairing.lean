module

public import Gap.Recovery.Section10.ActualWeakSphericalPhasePairing
public import Gap.Recovery.PhysicalRecoveryBoundedChain

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

namespace RecoveryRetainedSelection

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

/-- Exact weak P32 pairing for the actual selected phase row. The actual F
is the original second-marker resolvent, the marker rδ=χ0(F)φ(f), the
activation u is the literal detector density square root, and both L
components solve the physical equation from the actual P29 estimate.
This is an identity, independent of the still-needed mixed estimate. -/
theorem sec10_actual_weak_phase_row
    (i:ℕ){t h δ:ℝ}(ht:0<t)(hh:0<h)(hδ:0<δ)
    (W:Lp ℝ 2 (weighted (I k).ρ))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,φ x∈Icc 0 1)(freq:ℝ):
    let n:=(I k).dim
    let hn:0<n :=zero_lt_two.trans_le (I k).dim_ge
    let s:=r.s k
    let ρ:=(I k).ρ
    let f:=P.list.f i
    let u:=fun x=>activatedFactor K (P.ctx i t x)
    let F:=(weightedGraphShift hn (p k) (I k).pair.1.continuous
      (mul_pos hδ (r.scale_pos k))).symm W
    let χ:=risingCutoff (1/3) (2/3)
    let m:=fun x=>χ (roundH2Value F x)*φ (f x)
    let gR:=fun x=>u x*Real.cos (freq*f x)
    let gI:=fun x=>u x*Real.sin (freq*f x)
    let νR:=fun x=>φ (f x)*Real.cos (freq*f x)
    let νI:=fun x=>φ (f x)*Real.sin (freq*f x)
    let dR:=fun x=> νR x • (deriv χ (roundH2Value F x) • roundH2Gradient F x)
        +χ (roundH2Value F x) • gradS νR x
    let dI:=fun x=> νI x • (deriv χ (roundH2Value F x) • roundH2Gradient F x)
        +χ (roundH2Value F x) • gradS νI x
    ∀ (QR QI:RoundDomain n)(hR:MemLp (ρ*gR) 2 (round n))(hI:MemLp (ρ*gI) 2 (round n)),
      roundH2D n QR=s⁻¹ • (hR.toLp (ρ*gR)-roundHeatL2At hn (h*t) (hR.toLp (ρ*gR)))→
      roundH2D n QI=s⁻¹ • (hI.toLp (ρ*gI)-roundHeatL2At hn (h*t) (hI.toLp (ρ*gI)))→
      s*((∫ x,⟪roundH2Gradient QR x,dR x⟫_ℝ∂round n)+
        ∫ x,⟪roundH2Gradient QI x,dI x⟫_ℝ∂round n)=
      ∫ y,∫ x,kernel n (h*t) x y*markerPhase (u y) (m y) (m x) freq (f x-f y)
        ∂round n∂weighted ρ:=by
  intro n hn s ρ f u F χ m gR gI νR νI dR dI QR QI hR hI hQR hQI
  have hf:ContDiff ℝ ∞ f:=P.list.f_smooth i
  have hU:Measurable u:=by
    exact (((risingCutoff_smooth (1/3) (2/3)).continuous.comp
      (activationWeight_smooth K).continuous).measurable.comp
      (Measurable.of_uncurry_left (P.ctx_measurable i)))
  have hUB:∀x,|u x|≤1:=by
    intro x
    change |risingCutoff (1/3) (2/3) (activationWeight K (P.ctx i t x))|≤1
    rw [abs_of_nonneg (risingCutoff_nonneg _ _ _)]
    exact risingCutoff_le_one _ _ _
  have hχ:Measurable (fun x=>χ (roundH2Value F x)):=
    (risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
      (Lp.stronglyMeasurable (roundH2Value F)).measurable
  have hm:Measurable m:=hχ.mul (hφ.continuous.measurable.comp hf.continuous.measurable)
  have hmB:∀x,|m x|≤1:=by
    intro x
    change |χ (roundH2Value F x)*φ (f x)|≤1
    rw [abs_mul,abs_of_nonneg (risingCutoff_nonneg _ _ _),abs_of_nonneg (hφB _).1]
    exact mul_le_one₀ (risingCutoff_le_one _ _ _) (hφB _).1 (hφB _).2
  have hF:=recovery_rising_jet (a:=(1/3:ℝ)) (b:=(2/3:ℝ)) (by norm_num)
    (roundDomain_volumeHOne F)
  have hνR:ContDiff ℝ ∞ νR:=
    (hφ.comp hf).mul (Real.contDiff_cos.comp (contDiff_const.mul hf))
  have hνI:ContDiff ℝ ∞ νI:=
    (hφ.comp hf).mul (Real.contDiff_sin.comp (contDiff_const.mul hf))
  have hJetR:VolumeHOne (fun x=>m x*Real.cos (freq*f x)) dR:=by
    apply volumeHOne_congr_ae (volumeHOne_mul_smooth hF hνR) ?_ (EventuallyEq.rfl)
    exact Eventually.of_forall fun x=>by
      change χ (roundH2Value F x)*(φ (f x)*Real.cos (freq*f x)) =
        (χ (roundH2Value F x)*φ (f x))*Real.cos (freq*f x)
      ring
  have hJetI:VolumeHOne (fun x=>m x*Real.sin (freq*f x)) dI:=by
    apply volumeHOne_congr_ae (volumeHOne_mul_smooth hF hνI) ?_ (EventuallyEq.rfl)
    exact Eventually.of_forall fun x=>by
      change χ (roundH2Value F x)*(φ (f x)*Real.sin (freq*f x)) =
        (χ (roundH2Value F x)*φ (f x))*Real.sin (freq*f x)
      ring
  have hEqR:=actual_weak_phase_primitive_equation hn (I k).pair (mul_pos hh ht) (r.scale_pos k) hR QR hQR
  have hEqI:=actual_weak_phase_primitive_equation hn (I k).pair (mul_pos hh ht) (r.scale_pos k) hI QI hQI
  refine weak_actual_round_oscillatory_heat_pairing hn (I k).pair (mul_pos hh ht)
    u m f QR QI dR dI freq s hU hUB hm hmB hf.continuous.measurable hJetR hJetI ?_ ?_
  · filter_upwards [hEqR] with x hx
    simpa only [gR, mul_assoc] using hx
  · filter_upwards [hEqI] with x hx
    simpa only [gI, mul_assoc] using hx

end RecoveryRetainedSelection

end YauGap.Recovery
