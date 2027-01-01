module
public import Gap.Recovery.ActualRecoveryM27GlobalBound
public import Gap.Recovery.ActualRecoveryM27GlobalCosts
public import Gap.Recovery.ActualRecoveryM27OtherCosts
public import Gap.Recovery.ActualRecoveryM26PhysicalBounds

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace RecoveryGradientList
open scoped ENNReal ContDiff InnerProductSpace NNReal

set_option maxHeartbeats 3200000 in
/-- The exact finite-list original M:27 two costs in physical s⁻¹ units.
All terms carrying a shorter fraction have the same r^λ, and the
remaining two terms depend only on the actual original corrected tensor
and the shrinking common horizon. The constants are fixed before the
dimension, list and time. -/
theorem actual_recovery_M27_physical_budget {C w D : ℝ}
    (hC : 0≤C) (hw : 0<w) (hD : 0≤D) :
    ∃ K>0, ∀ {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
      (hn₂ : 2≤n) (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
      {s : ℝ} {ι : Type*} (Q : ℕ→CommonPhysicalSources hn p pair s ι)
      (L : RecoveryGradientList n ℕ) (hρ : L.ρ=ρ) (hs : L.s=s)
      (η : ℕ→ℝ→Amb n→ℝ) (dη : ℕ→ℝ→Amb n→Amb n)
      (J : L.WeakRecoveryJets hn (L.localRecoveryCharge η))
      (B : ∀ i∈L.indices,Transport.Range (Q i) (1/8) 16 L.T)
      (hT₁ : L.T≤1) (hT₀ : 0≤L.T)
      (a b : Amb n→ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
      (hm : ∀ i,L.weight i=ENNReal.ofReal (amplitudeLevel i)^2)
      (hf : ∀ i,L.f i=(amplitudeLevel i)⁻¹ • a) (hbEq : ∀ i,L.b i=(amplitudeLevel i)⁻¹ • b)
      (hηm : ∀ i,Measurable (Function.uncurry (η i)))
      (hdηm : ∀ i∈L.indices,Measurable (Function.uncurry (dη i)))
      (hη : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,VolumeHOne (η i t) (dη i t))
      (hBox : ∀ i t x,η i t x∈Icc (0:ℝ) 1)
      (hSupp : ∀ i∈L.indices,∀ t x,‖x‖=Real.sqrt n→0<η i t x→
        a x/amplitudeLevel i∈Icc (1/4:ℝ) 6 ∧ x∈centralBand (1/8) 16 s (Q i).scale t)
      (hWeight : ∀ i∈L.indices,∀ t,∀ᵐ x ∂weighted ρ,0<η i t x→w≤(Q i).weight x ∧ |L.b i x|≤D)
      (hMul : ∀ i∈L.indices,∀ t∈Ioc 0 L.T,∀ {Y : Amb n→ℝ}, ContDiff ℝ ∞ Y →
        (∫ x,Y x^2*‖dη i t x‖^2 ∂round n)≤C*(∫ x,t⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n)),
      let H := ENNReal.ofReal (8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
      let F := (5:ℝ≥0∞)*H
      let G := recoveryBracket L.indices L.weight L.T (fun i t=>∫⁻ x,ENNReal.ofReal ⟪A x (dη i t x),dη i t x⟫_ℝ ∂weighted ρ)
      let M := F*∫⁻ x,ENNReal.ofReal (16*a x^2) ∂weighted ρ
      let N := F*∫⁻ x,ENNReal.ofReal ⟪A x (gradS b x),gradS b x⟫_ℝ ∂weighted ρ
      let Z := F*∫⁻ x,ENNReal.ofReal (s⁻¹*hsSq (correctedTensor ρ A s a b x)) ∂round n
      let P := F*∫⁻ x,ENNReal.ofReal (s*‖gradS a x‖^2) ∂round n
      (recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (recoveryEtaCorrectedCost A ρ s L η i t))≤Z) ∧
      (∀ r∈Ioc (0:ℝ) 1,
        recoveryBracket L.indices L.weight L.T (fun i t=>ENNReal.ofReal (weakRemainderCost J A i t (r*t)))≤
          ENNReal.ofReal K*(ENNReal.ofReal (r^(49/100:ℝ))*
            (ENNReal.ofReal (2/w)*(ENNReal.ofReal (D^2)*G+N)+ENNReal.ofReal (D+D^2/w)*M+G)+
            Z+ENNReal.ofReal L.T*P)) := by
  obtain ⟨K,hK,hGlobal⟩ := actual_recovery_M27_global_bracket hC hw hD
  refine ⟨K,hK,?_⟩
  intro n ρ A hn₂ hn p pair s ι Q L hρ hs η dη J B hT₁ hT₀ a b ha hb hm hf hbEq hηm hdηm hη hBox hSupp hWeight hMul H F G M N Z P
  have hs₀ : 0<s := hs ▸ L.scale_pos
  have hTU : ∀ i∈L.indices,2*L.T≤(Q i).U := fun i hi=>(B i hi).hU
  have hbSm (i : ℕ) (_hi : i∈L.indices) : ContDiff ℝ ∞ (L.b i) := by rw [hbEq]; exact hb.const_smul ((amplitudeLevel i)⁻¹)
  have hCurrent := actual_recovery_M27_current_bracket Q L hs₀ η dη (fun i _=>hηm i) hdηm hbSm hη (fun i _ t _=>hBox i t)
    hw hD (fun i hi t _=>hWeight i hi t) a b hb hm hbEq hηm hTU hSupp
  have hCharge := (recovery_eta_charge_bracket_le Q hs₀.le L η).trans
    (actual_recovery_M26_charge_total L hρ hs Q a ha hm η (fun i _=>(Q i).weight) hηm hTU hSupp hw hD
      (fun i hi t=>(hWeight i hi t).mono fun x hx=>⟨hBox i t x,hx⟩))
  have hWindow := recovery_eta_window_bracket_le pair L dη
  have hCorrected := recovery_eta_corrected_bracket_le Q L hρ hs a b ha hb hm hf hbEq η hηm hTU hSupp
  have hStationary := recovery_eta_stationary_bracket_le Q L hs₀ a ha hm hf η hηm hTU hSupp
  refine ⟨hCorrected,?_⟩
  intro r hr
  have h := hGlobal hn₂ hn p pair Q L hρ hs η dη (fun i t=>rfl) J B hT₁ hT₀ hr (fun i _=>hηm i) hdηm hbSm hη
    (fun i _ t _=>hBox i t) (fun i hi t _ x hx hη=>(hSupp i hi t x hx hη).2)
    (fun i hi t _=>hWeight i hi t) hMul
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ bot_le
      exact add_le_add (add_le_add hCurrent hCharge) hWindow
    · exact hCorrected
  · exact mul_le_mul_of_nonneg_left hStationary bot_le

end YauGap.Recovery
