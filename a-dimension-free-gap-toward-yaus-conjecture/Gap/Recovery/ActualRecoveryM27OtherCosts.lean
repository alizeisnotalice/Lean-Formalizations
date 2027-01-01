module
public import Gap.Recovery.ActualRecoveryM27Bracket
public import Gap.Recovery.ActualRecoveryM27Original

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {hn : 0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Directly compare the real charge integral to the actual M:26 positive
charge-and-quotient integral, with no unproved integrability needed. -/
theorem recovery_eta_charge_cost_le (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0≤s) (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ)
    (i : ℕ) (t : ℝ) : ENNReal.ofReal (Components.cost Q (η i t*L.b i))≤
      ∫⁻ x,ENNReal.ofReal (|L.localRecoveryCharge η i t x|+
        (L.localRecoveryCharge η i t x)^2/Q.weight x) ∂weighted ρ := by
  unfold Components.cost
  by_cases h : Integrable (fun x=>(η i t*L.b i) x^2/Q.weight x) (weighted ρ)
  · rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x=>div_nonneg (sq_nonneg _) ((Q.weight_bounded hs).1 x))]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [integral_undef h,ENNReal.ofReal_zero]
    exact bot_le

theorem recovery_eta_charge_bracket_le (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (hs : 0≤s) (L : RecoveryGradientList n ℕ) (η : ℕ→ℝ→Amb n→ℝ) :
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaChargeCost Q L η i t))≤
    recoveryBracket L.indices L.weight L.T (fun i t=>∫⁻ x,ENNReal.ofReal (|L.localRecoveryCharge η i t x|+
      (L.localRecoveryCharge η i t x)^2/(Q i).weight x) ∂weighted ρ) := by
  apply recoveryBracket_mono_ae
  intro i hi
  exact ae_of_all _ fun t=>recovery_eta_charge_cost_le (Q i) hs L η i t

theorem recovery_eta_window_bracket_le (pair : SmoothPair ρ A)
    (L : RecoveryGradientList n ℕ) (dη : ℕ→ℝ→Amb n→Amb n) :
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaWindowCost A ρ dη i t))≤
      recoveryBracket L.indices L.weight L.T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ) := by
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [] with t
  unfold recoveryEtaWindowCost
  by_cases h : Integrable (fun x=>⟪A x (dη i t x),dη i t x⟫_ℝ) (weighted ρ)
  · rw [ofReal_integral_eq_lintegral_ofReal h
      (pair.2.2.1.2.1.mono fun x hx=>(pair.2.2.2 x hx).2.1.2.2.1 _)]
  · rw [integral_undef h,ENNReal.ofReal_zero]
    exact bot_le

theorem recovery_eta_corrected_bracket_le
    (Q : ℕ→CommonPhysicalSources hn p pair s ι)
    (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
    (a b : Amb n→ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hbEq : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
    (η : ℕ→ℝ→Amb n→ℝ) (hηm : ∀ i,Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n→0<η i t x→
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaCorrectedCost A ρ s L η i t))≤
      (5:ℝ≥0∞)*H*∫⁻ x,ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b x)) ∂round n := by
  intro H
  have h := actual_recovery_M27_original L hρ hs Q a b ha hb hm hf hbEq η hηm hTU hSupp
  refine (recoveryBracket_mono_ae _ _ _ ?_).trans h
  intro i hi
  filter_upwards [] with t
  unfold recoveryEtaCorrectedCost RecoveryGradientList.detectorOriginal
  rw [hρ,hs,integral_const_mul]

theorem recovery_eta_stationary_bracket_le
    (Q : ℕ→CommonPhysicalSources hn p pair s ι) (L : RecoveryGradientList n ℕ) (hs : 0<s)
    (a : Amb n→ℝ) (ha : ContDiff ℝ ∞ a)
    (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
    (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a)
    (η : ℕ→ℝ→Amb n→ℝ) (hηm : ∀ i,Measurable (Function.uncurry (η i)))
    (hTU : ∀ i∈L.indices,2*L.T≤(Q i).U)
    (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n→0<η i t x→
      a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t) :
    let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaStationaryCost s L η i t))≤
      (5:ℝ≥0∞)*H*∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n := by
  intro H
  have h := actual_recovery_M25_scaled_stationary Q hs L.indices a η hηm hTU hSupp
    (gradS a) (contDiff_gradS ha).continuous.measurable
  simp_rw [← hm] at h
  refine (recoveryBracket_mono_ae _ _ _ ?_).trans h
  intro i hi
  filter_upwards [] with t
  unfold recoveryEtaStationaryCost
  have hiF : IntegrableOn (fun x=>s*‖gradS (L.f i) x‖^2) {x|0<η i t x} (round n) :=
    ((round_integrable_of_continuous (show Continuous (fun x=>‖gradS (L.f i) x‖^2) from
      (contDiff_gradS (L.f_smooth i)).continuous.norm.pow 2)).const_mul s).integrableOn
  rw [ofReal_integral_eq_lintegral_ofReal hiF (ae_of_all _ fun _=>mul_nonneg hs.le (sq_nonneg _)),hf,gradS_smul _ ha]
  exact le_rfl

end YauGap.Recovery
