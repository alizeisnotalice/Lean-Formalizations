module

public import Gap.Recovery.Section10.ActualRetainedPhasePointScore
public import Gap.Recovery.AnnulusScoreTime
public import Gap.Recovery.ActualRecoveryForwardReceiver

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Interval

namespace RecoveryRetainedSelection
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

theorem sec10_score_factor_eq (i:ℕ)(t ℓ:ℝ)(x:Amb (I k).dim):
    (∫y,normalScoreEnergy (I k).dim (I k).A x ℓ y * P.sec10ScoreWeight i t y
        ∂weighted (I k).ρ)=
      ∫y,normalHeatScore (I k).A ℓ x y
        ∂((P.Q i).law.restrict (centralBand (1/8) 16 (r.s k) (P.Q i).scale t)):=by
  let _ : IsProbabilityMeasure (weighted (I k).ρ):=(I k).pair.2.2.1.1
  rw [←recoveryBandWeight_law (P.Q i) (r.scale_pos k) t]
  have hM:Measurable (fun y=>ENNReal.ofReal (recoveryBandWeight (P.Q i) t y)):=
    ((recoveryBandWeight_measurable (P.Q i) (r.scale_pos k)).comp
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hM
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by
    have hw:0≤recoveryBandWeight (P.Q i) t y:=by
      unfold recoveryBandWeight
      by_cases hy:y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t
      · rw [indicator_of_mem hy];exact ((P.Q i).weight_bounded (r.scale_pos k).le).1 y
      · rw [indicator_of_notMem hy]
    change normalScoreEnergy (I k).dim (I k).A x ℓ y * P.sec10ScoreWeight i t y =
      (ENNReal.ofReal (recoveryBandWeight (P.Q i) t y)).toReal • normalHeatScore (I k).A ℓ x y
    rw [ENNReal.toReal_ofReal hw,smul_eq_mul]
    change normalHeatScore (I k).A ℓ x y*recoveryBandWeight (P.Q i) t y=
      recoveryBandWeight (P.Q i) t y*normalHeatScore (I k).A ℓ x y
    ring

/-- Exact M19 annular projected normal score after M12. The required
time integrability is stated explicitly until the actual joint compact
kernel argument is installed. There is no assumed angular estimate:
the true ψ angle remains on the right-hand side. -/
theorem sec10_phase_annulus_score
    (hj:j∈Finset.Icc 2 J)(hK:0<K):
    ∃ C≥0,∀i∈P.indices,∀t∈Ioc 0 T,
      2*t≤(P.Q i).U→
      ((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)*t^48≤1→
      ∀h∈Ioc (0:ℝ) 1,∀x:Amb (I k).dim,‖x‖=Real.sqrt (I k).dim→
      ∀ zband:ℤ,x∈dyadicBand (r.s k) (P.Q i).scale zband t→
      ∀ e:Amb (I k).dim ⊗[ℝ] Amb (I k).dim,‖e‖=1→
      ∀ z:Amb (I k).dim→ℝ,Measurable z→(∀y,|z y|≤1)→
      let n:=(I k).dim
      let A:=(I k).A
      let τ:=weighted (I k).ρ
      let g:=fun y=>activatedFactor K (P.ctx i t y)*z y
      let d:=fun ℓ=>∫y,kernel n ℓ x y*P.sec10Psi i t y*projectedLineGap n A e y∂τ
      let q:=fun ℓ=>∫y,normalScoreEnergy n A x ℓ y*P.sec10ScoreWeight i t y∂τ
      let l:=h*t
      IntervalIntegrable d volume (l/2) l→IntervalIntegrable q volume (l/2) l→
      ‖∫ℓ in l/2..l,lineComplement e (normalScoreVector n τ A g ℓ x)‖^2≤
        C*(r.s k)*h^(49/100:ℝ)*
          Real.exp (-(Real.log 2)^2*(zband:ℝ)^2/491520000)*
          ((∫ℓ in l/2..l,d ℓ)/l):=by
  obtain ⟨D,hD,hScore⟩:=actual_common_score_m12 (c:=(1/8:ℝ)) (C:=16) (by norm_num) (by norm_num)
  let a:=c j*(1/4:ℝ)^4
  have ha : 0<a:=mul_pos (hc j) (by norm_num)
  let C:=a⁻¹*D*(1/2:ℝ)^(-(51/100:ℝ))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro i hi t ht hTU hsmall h hh x hx zband hband e he z hz hzB n A τ g d q l hd hq
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hl:0<l:=mul_pos hh.1 ht.1
  have hle:l/2≤l:=by linarith
  let μ:=volume.restrict (Ioc (l/2) l)
  have hD₀:0≤ᵐ[μ] d:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    apply integral_nonneg_of_ae
    filter_upwards [(I k).pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn ((half_pos hl).trans hℓ.1) hx hy).le
      (activationEnlargement_between K _).1)
      (projectedLineGap_and_normal_CS hn (I k).pair hy he (gradS (kernel n ℓ x) y)).1
  have hQ₀:0≤ᵐ[μ] q:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    apply integral_nonneg_of_ae
    filter_upwards [(I k).pair.2.2.1.2.1,(I k).pair.2.2.1.2.2.2.1] with y hy hAy
    have hW:0≤P.sec10ScoreWeight i t y:=by
      unfold sec10ScoreWeight
      by_cases hs:y∈centralBand (1/8) 16 (r.s k) (P.Q i).scale t
      · rw [indicator_of_mem hs];exact ((P.Q i).weight_bounded (r.scale_pos k).le).1 y
      · rw [indicator_of_notMem hs]
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _)
      (kernel_positive hn ((half_pos hl).trans hℓ.1) hx hy).le) hW
  have hS:∀ᵐℓ∂μ,‖lineComplement e (normalScoreVector n τ A g ℓ x)‖^2≤
      (Real.sqrt a⁻¹)^2*d ℓ*q ℓ:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
    rw [Real.sq_sqrt (inv_nonneg.mpr ha.le)]
    exact P.sec10_phase_point_score hj hK i hi t ((half_pos hl).trans hℓ.1) hx he hz hzB
  have hM:=projected_score_integral_sq μ (Real.sqrt_nonneg _) hd.1 hq.1 hD₀ hQ₀ hS
  rw [←intervalIntegral.integral_of_le hle,←intervalIntegral.integral_of_le hle,
      ←intervalIntegral.integral_of_le hle,Real.sq_sqrt (inv_nonneg.mpr ha.le)] at hM
  have hQbound:=hScore hn (P.Q i) (r.scale_pos k) ht.1 hTU hsmall
    (h:=h/2) (half_pos hh.1) (by linarith only [hh.2]) hx zband hband
  have heq₁:h/2*t=l/2:=by dsimp [l];ring
  have heq₂:2*(h/2)*t=l:=by dsimp [l];ring
  rw [heq₁,heq₂] at hQbound
  have hQbound' : (∫ℓ in l/2..l,q ℓ)≤D*(r.s k/t)*(h/2)^(-(51/100:ℝ))*
        Real.exp (-(Real.log 2)^2*(zband:ℝ)^2/491520000):=by
    change (∫ℓ in l/2..l,∫y,normalScoreEnergy (I k).dim (I k).A x ℓ y*P.sec10ScoreWeight i t y∂weighted (I k).ρ)≤_
    simp_rw [P.sec10_score_factor_eq i t _ x]
    exact hQbound
  have hDI : 0≤∫ℓ in l/2..l,d ℓ:=by
    rw [intervalIntegral.integral_of_le hle];exact integral_nonneg_of_ae hD₀
  refine hM.trans (le_trans (mul_le_mul_of_nonneg_left hQbound' (mul_nonneg (inv_nonneg.mpr ha.le) hDI)) ?_)
  apply le_of_eq
  dsimp [C,l]
  rw [show h/2=h*(1/2:ℝ) by ring,Real.mul_rpow hh.1.le (by norm_num : (0:ℝ)≤1/2)]
  -- Convert h^(-51/100) to h^(49/100)/h.
  have hPow:h^(-(51/100:ℝ))=h^(49/100:ℝ)/h:=by
    calc
      _ = h^((49/100:ℝ)-1):=by norm_num
      _ = h^(49/100:ℝ)/h^((1:ℝ)):=Real.rpow_sub hh.1 _ _
      _ = _:=by rw [Real.rpow_one]
  rw [hPow]
  field_simp [hh.1.ne',ht.1.ne',ha.ne'] <;> ring

end RecoveryRetainedSelection

end YauGap.Recovery
