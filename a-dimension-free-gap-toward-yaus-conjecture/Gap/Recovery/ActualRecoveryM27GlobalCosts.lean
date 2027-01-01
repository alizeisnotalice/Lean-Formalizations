module
public import Gap.Recovery.ActualRecoveryM27Bracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem recovery_eta_stress_cost_measurable (pair : SmoothPair ρ A)
    (η : ℕ → ℝ → Amb n → ℝ) (i : ℕ) (hη : Measurable (Function.uncurry (η i)))
    (v : Amb n→Amb n) (hv : Measurable v) :
      Measurable (fun t=>ENNReal.ofReal (∫ x in {x|0<η i t x},⟪A x (v x),v x⟫_ℝ ∂weighted ρ)) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let S := {z : ℝ×Amb n|0<η i z.1 z.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hη
  have h0 : Measurable (fun x=>⟪A x (v x),v x⟫_ℝ) :=
    (((continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable.comp
      (pair.2.1.continuous.measurable.prodMk hv))).inner hv
  have h1 : Measurable (fun t=>∫ x,S.indicator (fun z=>⟪A z.2 (v z.2),v z.2⟫_ℝ) (t,x) ∂weighted ρ) :=
    ((h0.comp measurable_snd).indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable (fun t=>∫ x in {x|0<η i t x},⟪A x (v x),v x⟫_ℝ ∂weighted ρ) := by
    convert h1 using 1
    funext t
    exact (integral_indicator (hS.preimage (measurable_const.prodMk measurable_id))).symm
  exact h2.ennreal_ofReal

set_option maxHeartbeats 1500000 in
theorem actual_recovery_M27_current_bracket
    (Q : ℕ→CommonPhysicalSources hn p pair s ι) (L : RecoveryGradientList n ℕ)
    (hs : 0<s) (η : ℕ→ℝ→Amb n→ℝ) (dη : ℕ→ℝ→Amb n→Amb n)
    (hηm : ∀ i∈L.indices,Measurable (Function.uncurry (η i)))
    (hdηm : ∀ i∈L.indices,Measurable (Function.uncurry (dη i)))
    (hbSmooth : ∀ i∈L.indices,ContDiff ℝ ∞ (L.b i))
    (hη : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,VolumeHOne (η i t) (dη i t))
    (hBox : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ x,η i t x∈Icc (0:ℝ) 1)
    {w D : ℝ} (hw : 0<w) (hD : 0≤D)
    (hWeight : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |L.b i x|≤D)
    (a b : Amb n→ℝ) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hbEq : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (hAllEta : ∀ i,Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n→0<η i t x→
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaCurrent Q L η dη i t))≤
      ENNReal.ofReal (2/w)*(ENNReal.ofReal (D^2)*recoveryBracket L.indices L.weight L.T
        (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)+
        (5:ℝ≥0∞)*H*∫⁻ x,ENNReal.ofReal ⟪A x (gradS b x),gradS b x⟫_ℝ ∂weighted ρ) := by
  intro H
  let E i t := ENNReal.ofReal (recoveryEtaWindowCost A ρ dη i t)
  let F i t := ENNReal.ofReal (∫ x in {x|0<η i t x},⟪A x (gradS (L.b i) x),gradS (L.b i) x⟫_ℝ ∂weighted ρ)
  have hEm (i : ℕ) (hi : i∈L.indices) : Measurable (E i) :=
    (recovery_eta_cost_measurable Q L η dη i (hηm i hi) (hdηm i hi) (hbSmooth i hi)).2.2.1.ennreal_ofReal
  have hFm (i : ℕ) (hi : i∈L.indices) : Measurable (F i) :=
    recovery_eta_stress_cost_measurable pair η i (hηm i hi) _ (contDiff_gradS (hbSmooth i hi)).continuous.measurable
  have hWm (i : ℕ) : Measurable (Q i).weight := by
    unfold CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun j _=>((((Lp.stronglyMeasurable
      (weightedH2Value p ((Q i).component j).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  have hBound : recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaCurrent Q L η dη i t)) ≤
      recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (2/w)*(ENNReal.ofReal (D^2)*E i t+F i t)) := by
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)] with t (ht : t∈Ioc 0 L.T)
    have h := (actual_recovery_M27_current_cost hn p pair (η i t) (L.b i) (Q i).weight (dη i t)
      ((hηm i hi).comp (measurable_const.prodMk measurable_id))
      ((hdηm i hi).comp (measurable_const.prodMk measurable_id))
      (hWm i) (hη i hi t ht) (hbSmooth i hi) (ae_of_all _ (hBox i hi t ht)) hw hD (hWeight i hi t ht)).2.2.2.2
    have hE : 0≤recoveryEtaWindowCost A ρ dη i t := by
      apply integral_nonneg_of_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      exact (pair.2.2.2 x hx).2.1.2.2.1 _
    have hF : 0≤(∫ x in {x|0<η i t x},⟪A x (gradS (L.b i) x),gradS (L.b i) x⟫_ℝ ∂weighted ρ) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_of_ae pair.2.2.1.2.1] with x hx
      exact (pair.2.2.2 x hx).2.1.2.2.1 _
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    change ENNReal.ofReal ((2/w)*(D^2*recoveryEtaWindowCost A ρ dη i t+_))=_
    rw [ENNReal.ofReal_mul (by positivity : 0≤2/w),ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hE) hF,
      ENNReal.ofReal_mul (sq_nonneg _)]
  refine hBound.trans ?_
  rw [recoveryBracket_const_mul _ _ _ (F:=fun i t=>ENNReal.ofReal (D^2)*E i t+F i t)
      (fun i hi=>((hEm i hi).const_mul _).add (hFm i hi)),
    recoveryBracket_add _ _ _ (F:=fun i t=>ENNReal.ofReal (D^2)*E i t) (G:=F) (fun i hi=>(hEm i hi).const_mul _),
    recoveryBracket_const_mul _ _ _ hEm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ bot_le
    apply recoveryBracket_mono_ae
    intro i hi
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)] with t (ht : t∈Ioc 0 L.T)
    have hL : MemLp (dη i t) 2 (weighted ρ) :=
      ((hη i hi t ht).2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
    exact (ofReal_integral_eq_lintegral_ofReal (weak_stress_energy_integrable pair hL)
      (pair.2.2.1.2.1.mono fun x hx=>(pair.2.2.2 x hx).2.1.2.2.1 _)).le
  · have h := actual_recovery_intrinsic_scaled_stationary Q hs L.indices a η hAllEta hTU hSupp
      (gradS b) (contDiff_gradS hb).continuous.measurable
    simp_rw [← hm] at h
    refine (recoveryBracket_mono_ae _ _ _ ?_).trans h
    intro i hi
    filter_upwards [] with t
    have hL : MemLp (gradS (L.b i)) 2 (weighted ρ) :=
      ((memLp_roundSupport (round_support n) (contDiff_gradS (hbSmooth i hi)).continuous).smul_measure ENNReal.coe_lt_top.ne).mono_measure p.weighted_le
    unfold F
    rw [ofReal_integral_eq_lintegral_ofReal (weak_stress_energy_integrable pair hL).integrableOn
      (ae_restrict_of_ae (pair.2.2.1.2.1.mono fun x hx=>(pair.2.2.2 x hx).2.1.2.2.1 _))]
    simp only [hbEq,gradS_smul _ hb]
    exact le_rfl

end YauGap.Recovery
