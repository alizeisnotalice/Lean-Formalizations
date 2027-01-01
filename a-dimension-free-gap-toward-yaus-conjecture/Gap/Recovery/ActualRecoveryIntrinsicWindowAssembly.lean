module

public import Gap.Recovery.ActualRecoveryIntrinsicMoving
public import Gap.Recovery.ActualRecoveryIntrinsicSupportedJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {s : ℝ} {hs : 0 < s} {a : Amb n → ℝ} {ha : ContDiff ℝ ∞ a} {L : NNReal}

theorem recovery_restricted_intrinsic_measurable (pair : SmoothPair ρ A)
    (η : ℝ → Amb n → ℝ) (d : ℝ → Amb n → Amb n)
    (hη : Measurable (Function.uncurry η)) (hd : Measurable (Function.uncurry d)) :
    Measurable (fun t => ∫⁻ x in {x | 0<η t x},ENNReal.ofReal ⟪A x (d t x),d t x⟫_ℝ ∂weighted ρ) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let U := {z : ℝ×Amb n | 0<η z.1 z.2}
  let F t x := U.indicator (fun z=>ENNReal.ofReal ⟪A z.2 (d z.1 z.2),d z.1 z.2⟫_ℝ) (t,x)
  have hU : MeasurableSet U := measurableSet_lt measurable_const hη
  have hF : Measurable (Function.uncurry F) :=
    ((((continuous_fst.clm_apply continuous_snd : Continuous (fun z : End n×Amb n=>z.1 z.2)).measurable.comp
      ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk hd)).inner hd).ennreal_ofReal).indicator hU
  have h := hF.lintegral_prod_right' (ν := weighted ρ)
  have he (t : ℝ) : (∫⁻ x,F t x ∂weighted ρ) =
      ∫⁻ x in {x | 0<η t x}, ENNReal.ofReal ⟪A x (d t x),d t x⟫_ℝ ∂weighted ρ := by
    have hS : MeasurableSet {x | 0<η t x} := hU.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hS]
    rfl
  change Measurable (fun t => ∫⁻ x,F t x ∂weighted ρ) at h
  simpa only [he] using h


set_option maxHeartbeats 2000000 in
/-- The genuine first derivative of a nested window on the same retained
physical row, with all five actual derivative budgets assembled. The
right side is split into the two global stationary intrinsic gradients, two
fixed-order row gradients and the actual common moving-scale law
budget. The constant is chosen before every dimension and input. -/
theorem actual_recovery_window_intrinsic_gradient
    (w : RecoveryWindow) (hw : w.Valid)
    (hWindow : ∀ z, w.value z ≠ 0 →
      z 0 ∈ Icc (1/4:ℝ) 6 ∧ z 4 ∈ Icc (1/8:ℝ) 16) :
    ∃ D > 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} (hs : 0<s) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) {L : NNReal}
      (O : CommonOrderObstacleFamily hn p pair hs ha L) {j : ℕ} (hj : 0<j)
      (I : Finset ℕ) (hI : ∀ i∈I, i<O.N j)
      (M : RoundDomain n)
      (Q : ℕ → CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool)))
      {T : ℝ} (hT : 0<T) (hT₁ : T≤1) (hTU : ∀ i∈I,2*T≤(Q i).U)
      (hTail : ∀ i∈I,(2/3:ℝ)*(T^96/(Q i).U^144)≤(1/8)/2)
      (hNorm : (graphClipNorm p pair s (smoothGraphMap n ⟨a,ha⟩))^2≤4)
      (hL : LipschitzWith L dyadicAmplitudeCutoff)
      {vmin : ℝ} (hvmin : 0<vmin),
      let m i := ENNReal.ofReal (amplitudeLevel i)^2
      let ctx i := O.retainedContext j i (weightedH2Value p M) (Q i)
      let η i t x := w.value (ctx i t x)
      ∀ (hW : ∀ i∈I,∀ t,∀ᵐ x ∂weighted ρ,0<η i t x→vmin≤(Q i).weight x),
      let H := ENNReal.ofReal (8*Real.log 128 + Real.log ((2^52:ℝ)*128)/48)
      let B := ∑ i∈I,m i*∫⁻ t,∫⁻ x in centralBand (1/8) 16 s (Q i).scale t,
        ENNReal.ofReal (commonNormalizedScaleStressEnergy (Q i) t x) ∂(Q i).law ∂logTime T
      ∃ g : ℕ→ℝ→Amb n→Amb n,
      (∀ i∈I, Measurable (Function.uncurry (g i))) ∧
      (∀ i∈I,∀ t∈Ioc 0 T,VolumeHOne (η i t) (g i t)) ∧
      recoveryBracket I m T (fun i t => ∫⁻ x,ENNReal.ofReal ⟪A x (g i t x),g i t x⟫_ℝ ∂weighted ρ) ≤
        ENNReal.ofReal D * ((5:ℝ≥0∞)*H*(∫⁻ x, ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ) +
          H*ENNReal.ofReal (50*commonOrderCostBound L j) +
          H*ENNReal.ofReal (50*commonOrderCostBound L j) +
          (5:ℝ≥0∞)*H*(∫⁻ x, ENNReal.ofReal ⟪A x (roundH2Gradient M x),roundH2Gradient M x⟫_ℝ ∂weighted ρ) +
          ENNReal.ofReal vmin⁻¹*B) := by
  obtain ⟨D,hD,hWell⟩ := w.jet_supported_intrinsic_cost hw
  refine ⟨D,hD,?_⟩
  intro n ρ A hn p pair s hs a ha L O j hj I hI M Q T hT hT₁ hTU hTail hNorm hL vmin hvmin m ctx η hW H B
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  have hCtxt (i : ℕ) : Measurable (Function.uncurry (ctx i)) :=
    O.retainedContext_measurable j i (weightedH2Value p M) (Q i)
  have hη (i : ℕ) : Measurable (Function.uncurry (η i)) :=
    w.value_smooth.continuous.measurable.comp (hCtxt i)
  have hSupp (i : ℕ) (hi : i∈I) (t : ℝ) (x : Amb n) (_hx : ‖x‖=Real.sqrt n)
      (hη : 0<η i t x) :
      a x/amplitudeLevel i ∈ Icc (1/4:ℝ) 6 ∧
      x ∈ centralBand (1/8) 16 s (Q i).scale t := by
    have ho := hWindow (ctx i t x) hη.ne'
    have h4 : (Q i).scale t x/s ∈ Icc (1/8:ℝ) 16 := ho.2
    exact ⟨ho.1,⟨(le_div_iff₀ hs).mp h4.1,(div_le_iff₀ hs).mp h4.2⟩⟩
  choose dc hdm hJ h0 h1 h2 h3 h4 using
    (fun (i : ℕ) (hi : i∈I) => recovery_retained_context_jets O j i M (Q i) (hTU i hi))
  classical
  let DC (i : ℕ) (t : ℝ) (x : Amb n) (k : Fin 5) : Amb n :=
    if hi : i∈I then dc i hi t x k else 0
  let g (i : ℕ) (t : ℝ) (x : Amb n) : Amb n :=
    if hi : i∈I then
      (w.jet hw (recoveryContextGate T (ctx i) t) (dc i hi t) (hJ i hi t)).gradient x
    else 0
  let F (k : Fin 5) (i : ℕ) (t : ℝ) :=
    ∫⁻ x in {x | 0<η i t x},ENNReal.ofReal ⟪A x (DC i t x k),DC i t x k⟫_ℝ ∂weighted ρ
  have hDCm (k : Fin 5) (i : ℕ) (hi : i∈I) : Measurable (fun z : ℝ×Amb n => DC i z.1 z.2 k) := by
    simpa only [DC,dite_eq_left hi] using hdm i hi k
  have hF (k : Fin 5) (i : ℕ) (hi : i∈I) : Measurable (F k i) :=
    recovery_restricted_intrinsic_measurable pair (η i) (fun t x => DC i t x k) (hη i) (hDCm k i hi)
  have hCtxGate (i : ℕ) (k : Fin 5) : Measurable (fun z : ℝ×Amb n => recoveryContextGate T (ctx i) z.1 z.2 k) :=
    (measurable_pi_apply k).comp (recoveryContextGate_measurable T (hCtxt i))
  refine ⟨g,?_,?_,?_⟩
  · intro i hi
    have hM := w.jet_gradient_measurable hw (recoveryContextGate T (ctx i)) (dc i hi)
      (hJ i hi) (hCtxGate i) (hdm i hi)
    change Measurable (fun z : ℝ×Amb n => g i z.1 z.2)
    simpa only [g,dite_eq_left hi] using hM
  · intro i hi t ht
    let J := w.jet hw (recoveryContextGate T (ctx i) t) (dc i hi t) (hJ i hi t)
    apply volumeHOne_congr_ae J.isJet
    · exact ae_of_all _ fun x => by
        change J.value x = w.value (ctx i t x)
        rw [show J.value x = w.value (recoveryContextGate T (ctx i) t x) from
          w.jet_value hw _ _ _ x,recoveryContextGate_on_time ht]
    · exact ae_of_all _ fun x => by simp only [g,dite_eq_left hi,J]
  · have hTime : ∀ᵐ t ∂logTime T, t∈Ioc 0 T :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    have hRow (i : ℕ) (hi : i∈I) : ∀ᵐ t ∂logTime T,
        (∫⁻ x,ENNReal.ofReal ⟪A x (g i t x),g i t x⟫_ℝ ∂weighted ρ) ≤
          ENNReal.ofReal D*(∑ k : Fin 5,F k i t) := by
      filter_upwards [hTime] with t ht
      have h := hWell hn pair (recoveryContextGate T (ctx i) t) (dc i hi t)
        (fun k => (hCtxGate i k).comp (measurable_const.prodMk measurable_id))
        (fun k => (hdm i hi k).comp (measurable_const.prodMk measurable_id)) (hJ i hi t)
      simpa only [g,F,DC,dite_eq_left hi,recoveryContextGate_on_time ht] using h
    refine (recoveryBracket_mono_ae I m T hRow).trans ?_
    rw [recoveryBracket_const_mul I m T
      (fun i hi => Finset.measurable_sum _ (fun k _ => hF k i hi)),
      recoveryBracket_sum_coordinates I m T F hF]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have hB0 := actual_recovery_intrinsic_scaled_stationary Q hs I a η hη hTU hSupp
      (gradS a) (contDiff_gradS ha).continuous.measurable
    have hB3 := actual_recovery_intrinsic_scaled_stationary Q hs I a η hη hTU hSupp
      (roundH2Gradient M) (Lp.stronglyMeasurable _).measurable
    have hGraph := actual_recovery_base_intrinsic_costs O hj I hI hNorm hL
    have hB1 := actual_recovery_intrinsic_row_stationary Q hs I m η hη hTU
      (fun i hi t x hx hp => (hSupp i hi t x hx hp).2)
      (fun i => roundH2Gradient (recoveryBaseMarkerDomain O j i))
      (fun _ => (Lp.stronglyMeasurable _).measurable)
    have hB2 := actual_recovery_intrinsic_row_stationary Q hs I m η hη hTU
      (fun i hi t x hx hp => (hSupp i hi t x hx hp).2)
      (fun i => roundH2Gradient (O.up j i))
      (fun _ => (Lp.stronglyMeasurable _).measurable)
    have hB4 := actual_recovery_intrinsic_moving_cost Q hs I m η hη hTU hvmin
      (fun i hi t x hx hp => (hSupp i hi t x hx hp).2) hW
    have hF0 : recoveryBracket I m T (F 0) ≤
        (5:ℝ≥0∞)*H*(∫⁻ x, ENNReal.ofReal ⟪A x (gradS a x),gradS a x⟫_ℝ ∂weighted ρ) := by
      refine (recoveryBracket_mono_ae I m T ?_).trans hB0
      intro i hi
      filter_upwards [] with t
      simp only [F,DC,dite_eq_left hi,h0 i hi t]
      exact le_rfl
    have hF3 : recoveryBracket I m T (F 3) ≤
        (5:ℝ≥0∞)*H*(∫⁻ x, ENNReal.ofReal ⟪A x (roundH2Gradient M x),roundH2Gradient M x⟫_ℝ ∂weighted ρ) := by
      refine (recoveryBracket_mono_ae I m T ?_).trans hB3
      intro i hi
      filter_upwards [] with t
      simp only [F,DC,dite_eq_left hi,h3 i hi t]
      exact le_rfl
    have hF1 : recoveryBracket I m T (F 1) ≤ H*ENNReal.ofReal (50*commonOrderCostBound L j) := by
      refine (recoveryBracket_mono_ae I m T ?_).trans (hB1.trans (mul_le_mul_of_nonneg_left hGraph.1 bot_le))
      intro i hi
      filter_upwards [] with t
      simp only [F,DC,dite_eq_left hi,h1 i hi t]
      exact le_rfl
    have hF2 : recoveryBracket I m T (F 2) ≤ H*ENNReal.ofReal (50*commonOrderCostBound L j) := by
      refine (recoveryBracket_mono_ae I m T ?_).trans (hB2.trans (mul_le_mul_of_nonneg_left hGraph.2 bot_le))
      intro i hi
      filter_upwards [] with t
      simp only [F,DC,dite_eq_left hi,h2 i hi t]
      exact le_rfl
    have hF4 : recoveryBracket I m T (F 4) ≤ ENNReal.ofReal vmin⁻¹*B := by
      refine (recoveryBracket_mono_ae I m T ?_).trans hB4
      intro i hi
      filter_upwards [hTime] with t ht
      simp only [F,DC,dite_eq_left hi,h4 i hi t ht]
      exact le_rfl
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change recoveryBracket I m T (F 0) + (recoveryBracket I m T (F 1) +
      (recoveryBracket I m T (F 2) + (recoveryBracket I m T (F 3)+recoveryBracket I m T (F 4)))) ≤ _
    rw [← add_assoc,← add_assoc,← add_assoc]
    exact add_le_add (add_le_add (add_le_add (add_le_add hF0 hF1) hF2) hF3) hF4


end YauGap.Recovery
