module

public import Gap.Recovery.Section10.ActualRetainedPhaseScoreSource
public import Gap.Recovery.WeakDisplacementTrace
public import Gap.Recovery.ActualRecoveryForwardReceiver

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

namespace RecoveryRetainedSelection
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

/-- Starting law in the last paragraph after P32: u τ, not u² τ.
It has the same physical domination as the activated law. -/
def sec10MarkerStartingLaw (i:ℕ)(t:ℝ):Measure (Amb (I k).dim):=
  (weighted (I k).ρ).withDensity (fun y=>ENNReal.ofReal (activatedFactor K (P.ctx i t y)))

theorem sec10MarkerStartingLaw_dom (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    P.sec10MarkerStartingLaw i t≤ENNReal.ofReal ((c j*(1/4:ℝ)^4)⁻¹)•
      ((P.Q i).law.restrict (centralBand (1/8) 16 (r.s k) (P.Q i).scale t)):=by
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  have ha:0<c j*(1/4:ℝ)^4:=mul_pos (hc j) (by norm_num)
  have hM:Measurable (fun y=>ENNReal.ofReal (recoveryBandWeight (P.Q i) t y)):=
    ((recoveryBandWeight_measurable (P.Q i) (r.scale_pos k)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [←recoveryBandWeight_law (P.Q i) (r.scale_pos k) t,←withDensity_smul _ hM]
  unfold sec10MarkerStartingLaw
  apply withDensity_mono
  filter_upwards with y
  let u:=activatedFactor K (P.ctx i t y)
  change ENNReal.ofReal u≤ENNReal.ofReal ((c j*(1/4:ℝ)^4)⁻¹)*
      ENNReal.ofReal (recoveryBandWeight (P.Q i) t y)
  by_cases hu:u=0
  · rw [hu,ENNReal.ofReal_zero];exact bot_le
  have hw:P.sec10w i t y≠0:=by
    intro h;apply hu
    change risingCutoff (1/3) (2/3) (P.sec10w i t y)=0
    rw [h];exact risingCutoff_zero (by norm_num) (by norm_num)
  have hψ:P.sec10Psi i t y=1:=activationEnlargement_one_of_activation_ne_zero hK hw
  obtain ⟨hBand,hLo⟩:=P.sec10Psi_support hj hK i hi t y (by simp [hψ])
  unfold recoveryBandWeight
  rw [indicator_of_mem hBand,←ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  exact ENNReal.ofReal_le_ofReal ((risingCutoff_le_one _ _ _).trans ((one_le_div ha).mpr hLo |>.trans_eq (by ring)))

/-- A dimension-independent M31 movement estimate on the literal u τ
starting law. This is the exact marker movement term after P32, in
squared form. Its remaining input is the actual scalar marker gradient
cost (to be summed against the original weights). -/
theorem sec10_marker_movement_squared
    (hj:j∈Finset.Icc 2 J)(hK:0<K):
    ∃ C≥0,∀i∈P.indices,∀t∈Ioc 0 T,
      Transport.Range (P.Q i) (1/8) 16 T→
      ∀h∈Ioc (0:ℝ) 1,∀{m:Amb (I k).dim→ℝ}{dm:Amb (I k).dim→Amb (I k).dim},
      VolumeHOne m dm→
      (∫ y,∫ x,kernel (I k).dim (h*t) x y*(m x-m y)^2∂round (I k).dim
        ∂P.sec10MarkerStartingLaw i t)≤C*h^(49/100:ℝ)*
        ((r.s k)*(∫x,‖dm x‖^2∂round (I k).dim)):=by
  let a:=c j*(1/4:ℝ)^4
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  obtain ⟨D,hD,hFor⟩:=actual_recovery_forward_heat (c:=(1/8:ℝ)) (C:=16)
    (K:=a⁻¹) (by norm_num) (by norm_num) (inv_nonneg.mpr ha.le)
  let H:= (2+2/(1-(2:ℝ)^(-((1-(51/100:ℝ))/2)))^2)*D
  refine ⟨H,by dsimp [H];positivity,?_⟩
  intro i hi t ht hR h hh m dm hm
  let n:=(I k).dim
  let μ:=P.sec10MarkerStartingLaw i t
  let ν:= (P.Q i).law.restrict (centralBand (1/8) 16 (r.s k) (P.Q i).scale t)
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  let _ : IsFiniteMeasure (P.Q i).law := Transport.law_finite _ (r.scale_pos k).le
  let _ : IsFiniteMeasure ν:=by unfold ν;infer_instance
  let _ : IsFiniteMeasure (ENNReal.ofReal a⁻¹ • ν):=⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hDom:μ≤ENNReal.ofReal a⁻¹ • ν:=P.sec10MarkerStartingLaw_dom hj hK i hi t
  let _ : IsFiniteMeasure μ:=isFiniteMeasure_of_le _ hDom
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hμ:∀ᵐy∂μ,‖y‖=Real.sqrt n:=(withDensity_absolutelyContinuous _ _).ae_le (I k).pair.2.2.1.2.1
  have hAc:μ≪round n:=(withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le_smul (p k).weighted_le)
  let D₁:=D*(r.s k/t)*t^(51/100:ℝ)
  have hD₁:0≤D₁:=mul_nonneg (mul_nonneg hD (div_nonneg (r.scale_pos k).le ht.1.le)) (Real.rpow_nonneg ht.1.le _)
  have hDensity (l:ℝ)(hl:0<l)(hlt:l≤t)(x:Amb n)(hx:‖x‖=Real.sqrt n):
      (∫y,kernel n l y x∂μ)≤D₁*l^(-(51/100:ℝ)):=by
    have H₀:=(hFor hn (P.Q i) (r.scale_pos k) ht.1 (hR.time ht).1 (hR.time ht).2 hDom ⟨hl,hlt⟩ hx).1
    simp_rw [kernel_symm l _ x]
    apply H₀.trans_eq
    dsimp [D₁]
    rw [Real.div_rpow ht.1.le hl.le,Real.rpow_neg hl.le,div_eq_mul_inv]
    ring
  obtain ⟨_,hMove⟩:=round_heat_displacement_trace_weak hn hμ hAc hm hD₁
    (by norm_num: (51/100:ℝ)<1) (mul_pos hh.1 ht.1)
    (mul_le_of_le_one_left ht.1.le hh.2) hDensity
  simp_rw [kernel_symm (h*t) _ _]
  apply hMove.trans_eq
  have hDcalc:D₁*(h*t)^(1-(51/100:ℝ))=D*h^(49/100:ℝ)*r.s k:=by
    dsimp [D₁]
    rw [show (1-(51/100:ℝ))=(49/100:ℝ) by norm_num,Real.mul_rpow hh.1.le ht.1.le]
    have hT:t^(51/100:ℝ)*t^(49/100:ℝ)=t:=by
      rw [←Real.rpow_add ht.1,show (51/100:ℝ)+49/100=1 by norm_num,Real.rpow_one]
    calc
      _ = D*h^(49/100:ℝ)*(r.s k/t)*(t^(51/100:ℝ)*t^(49/100:ℝ)):=by ring
      _ = _ :=by rw [hT];field_simp [ht.1.ne']
  let q:ℝ := (2+2/(1-(2:ℝ)^(-((1-(51/100:ℝ))/2)))^2)
  change q*D₁*(h*t)^(1-(51/100:ℝ))*(∫ x,‖dm x‖^2∂round n)=
      (q*D)*h^(49/100:ℝ)*(r.s k*(∫ x,‖dm x‖^2∂round n))
  rw [mul_assoc q D₁ _,hDcalc]
  ring

end RecoveryRetainedSelection

end YauGap.Recovery
