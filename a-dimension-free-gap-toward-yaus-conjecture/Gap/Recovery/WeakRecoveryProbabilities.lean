module

public import Gap.Recovery.WeakRecoveryForwardBudgets
public import Gap.Recovery.WeakRecoveryClippedDisagreement
public import Gap.Recovery.WeakShortTimeBracketLimit
public import Gap.Recovery.WeakBufferedRecoveryCutoff

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection
open scoped ENNReal ContDiff Topology

set_option maxHeartbeats 2500000 in
/-- The actual M.35 probability limit from the common forward density,
the raw positive-source budget, the clipped volume estimates, and
the fixed-tolerance gradient conclusion (M:30). -/
theorem actual_weak_recovery_probabilities
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    (A : (k : ℕ) → Amb (n k) → End (n k)) (hPair : ∀ k, SmoothPair (L k).ρ (A k))
    {g : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ}
    (J : ∀ k,(L k).WeakRecoveryJets (hn k) (g k))
    (V β ψ : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (dβ dψ : (k : ℕ) → ι k → ℝ → Amb (n k) → Amb (n k))
    (hG : ∀ k i, Measurable (Function.uncurry (g k i)))
    (hV : ∀ k i, Measurable (Function.uncurry (V k i)))
    (hβm : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hψm : ∀ k i, Measurable (Function.uncurry (ψ k i)))
    (hdβ : ∀ k i,Measurable (Function.uncurry (dβ k i)))
    (hdψ : ∀ k i,Measurable (Function.uncurry (dψ k i)))
    (hβ : ∀ k i t,VolumeHOne (β k i t) (dβ k i t))
    (hψ : ∀ k i t,VolumeHOne (ψ k i t) (dψ k i t))
    (hψBox : ∀ k i t,∀ᵐ x ∂round (n k),ψ k i t x ∈ Icc (0:ℝ) 1)
    (hBox : ∀ k i t x, ‖x‖ = Real.sqrt (n k) → 0 ≤ β k i t x ∧ β k i t x ≤ 1)
    (hSupport : ∀ k i t x, ‖x‖ = Real.sqrt (n k) → β k i t x ≠ 1 → ψ k i t x = 0)
    (hStart : ∀ k i, i ∈ (L k).indices → ∀ᵐ t ∂logTime (L k).T, ∀ᵐ y ∂(L k).patch i t, ψ k i t y = 1)
    {D B E W M G : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hE : 0 ≤ E) (hW : 0 ≤ W) (hM : 0 ≤ M) (hG₀ : 0 ≤ G)
    (hForward : ∀ k, (L k).ForwardChargeData (g k) (V k) D B)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (hCutEnergy : ∀ k, recoveryBracket (L k).indices (L k).weight (L k).T (fun i t =>
      ENNReal.ofReal ((L k).s*(∫ x,‖dψ k i t x‖^2 ∂round (n k)))) ≤ ENNReal.ofReal E)
    (hVolume : ∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
      recoveryBracket (L k).indices (L k).weight (L k).T (RecoveryGradientList.weakClippedMassCost (J k) (β k) h) ≤ ENNReal.ofReal W ∧
      recoveryBracket (L k).indices (L k).weight (L k).T (RecoveryGradientList.weakClippedEnergy (J k) (β k) (dβ k) h) ≤
        ENNReal.ofReal (W*(h^(-1/16 : ℝ))^2))
    (hGrad : ∀ η > 0, ∀ h ∈ Ioc (0:ℝ) (1/4),
      limsup (fun k => ∫⁻ r,(L k).gradient η r ∂recoveryAverageLaw h) atTop ≤
        ENNReal.ofReal (G*(2*h)^(49/200 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      (∀ k h, h ∈ Ioo (0:ℝ) (1/8) →
        ((L k).observationLaw h 1).real (RecoveryGradientList.detectorCutoffBad (ψ k)) ≤ C*h^(49/100 : ℝ)) ∧
      ∀ η > 0, Tendsto (fun h => limsup (fun k =>
        ((L k).observationLaw h 1).real {p | η < ‖RecoveryGradientList.weakShortLocalField (J k) p‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Kχ,hKχ,hDetectorCut⟩ := RecoveryGradientList.bufferedDetectorCutoff_observation_mass_weak_bound
  let Cβ := (2+2/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let CY := (2+12/(1-(2:ℝ)^(-((1-(51/100 : ℝ))/2)))^2)
  let D₀ := D*(3:ℝ)^(51/100 : ℝ)
  let K0 := (Kχ+Cβ)*D*(4:ℝ)^(49/100 : ℝ)*E
  let CG := G*(4:ℝ)^(49/200 : ℝ)
  let CP := chargePotentialObservationConstant*D₀*D₀*B
  let CD := K0+(CY+4)*D*W
  let CF := Cβ*D*(2:ℝ)^(49/100 : ℝ)*W
  let CA := 6*D₀*D₀*B
  let C0 := 1+K0+CG+CP+CD+CF+CA
  have hCβ : 0 ≤ Cβ := by unfold Cβ; positivity
  have hCY : 0 ≤ CY := by unfold CY; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hK0 : 0 ≤ K0 := by unfold K0; positivity
  have hP0 : 0 ≤ chargePotentialObservationConstant := by unfold chargePotentialObservationConstant; positivity
  have hCG : 0 ≤ CG := by unfold CG; positivity
  have hCP : 0 ≤ CP := by unfold CP; positivity
  have hCD : 0 ≤ CD := by unfold CD; positivity
  have hCF : 0 ≤ CF := by unfold CF; positivity
  have hCA : 0 ≤ CA := by unfold CA; positivity
  have hC0 : 0 < C0 := by unfold C0; linarith only [hK0,hCG,hCP,hCD,hCF,hCA]
  have hK0C : K0 ≤ C0 := by unfold C0; linarith only [hCG,hCP,hCD,hCF,hCA]
  have hCGC : CG ≤ C0 := by unfold C0; linarith only [hK0,hCP,hCD,hCF,hCA]
  have hCPC : CP ≤ C0 := by unfold C0; linarith only [hK0,hCG,hCD,hCF,hCA]
  have hCDC : CD ≤ C0 := by unfold C0; linarith only [hK0,hCG,hCP,hCF,hCA]
  have hCFC : CF ≤ C0 := by unfold C0; linarith only [hK0,hCG,hCP,hCD,hCA]
  have hCAC : CA ≤ C0 := by unfold C0; linarith only [hK0,hCG,hCP,hCD,hCF]
  have hTarget (k : ℕ) : ∀ i ∈ (L k).indices, ∀ᵐ t ∂logTime (L k).T, ∀ l ∈ Ioc 0 t,
      ∀ x, ‖x‖ = Real.sqrt (n k) → (∫ y,kernel (n k) l y x ∂(L k).patch i t) ≤
        D*((L k).s/t)*(t/l)^(51/100 : ℝ) := by
    intro i hi
    filter_upwards [(hForward k).target i hi] with t he
    intro l hl x hx
    have hE : (∫ y,kernel (n k) l y x ∂(L k).patch i t) = ∫ y,kernel (n k) l x y ∂(L k).patch i t := by
      simp_rw [kernel_symm l (x := x)]
    rw [hE,show D*((L k).s/t)=D*(L k).s/t by ring]
    exact he l hl x hx
  have hU {h u : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (hu : 0 < u) (hu₂ : u ≤ 2)
      (t : ℝ) (ht : 0 ≤ t) : u*(2*h)*t ≤ t := by
    have h₁ : u*(2*h) ≤ 1 := by
      nlinarith only [mul_le_mul_of_nonneg_right hu₂ (show 0 ≤ 2*h from mul_nonneg (by norm_num) hh.1.le), hh.2.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ ht
  have hBox₂ (k : ℕ) (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      ∀ᵐ p ∂(L k).observationLaw h 2, 0 ≤ β k p.1 p.2.1 p.2.2.2 ∧ β k p.1 p.2.1 p.2.2.2 ≤ 1 :=
    ((L k).observationLaw_ae_sphere h 2).mono fun p hp => hBox k p.1 p.2.1 p.2.2.2 hp
  have hCut {h u : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (hu : 0 < u) (hu₂ : u ≤ 2) (k : ℕ) :
      (L k).observationLaw h u {p | β k p.1 p.2.1 p.2.2.2 ≠ 1} ≤ ENNReal.ofReal (K0*h^(49/100 : ℝ)) := by
    have hCostMeas (i : ι k) : Measurable (fun t => ENNReal.ofReal
        ((L k).s*(∫ x,‖dψ k i t x‖^2 ∂round (n k)))) :=
      ((((hdψ k i).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable).const_mul (L k).s).ennreal_ofReal
    have hCut₀ := (L k).observationLaw_cutoff_mass_weak_le (hn k) hh.1 hu hD (β k) (ψ k) (dψ k) (hβm k) (hψ k)
      (fun i _ => hCostMeas i)
      (hStart k) (fun i _ => ae_of_all _ fun t => (round_support (n k)).mono fun x hx => hSupport k i t x hx)
      (fun i hi => ((hTarget k i hi).and (logTime_ae_pos _)).mono fun t ht l hl x hx =>
        ht.1 l ⟨hl.1,hl.2.trans (hU hh hu hu₂ t ht.2.le)⟩ x hx)
    change _ ≤ ENNReal.ofReal (Cβ*D*(u*(2*h))^(49/100 : ℝ)) *
      recoveryBracket (L k).indices (L k).weight (L k).T (fun i t =>
        ENNReal.ofReal ((L k).s*(∫ x,‖dψ k i t x‖^2 ∂round (n k)))) at hCut₀
    have hU₀ : 0 ≤ u*(2*h) := mul_nonneg hu.le (mul_nonneg (by norm_num) hh.1.le)
    have hCoef : 0 ≤ Cβ*D*(u*(2*h))^(49/100 : ℝ) :=
      mul_nonneg (mul_nonneg hCβ hD) (Real.rpow_nonneg hU₀ _)
    refine hCut₀.trans
      ((mul_le_mul_of_nonneg_left (hCutEnergy k) bot_le).trans ?_)
    rw [← ENNReal.ofReal_mul hCoef]
    apply ENNReal.ofReal_le_ofReal
    have he : (u*(2*h))^(49/100 : ℝ) ≤ (4:ℝ)^(49/100 : ℝ)*h^(49/100 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hh.1.le]
      exact Real.rpow_le_rpow hU₀
        (by nlinarith only [mul_le_mul_of_nonneg_right hu₂ (show 0 ≤ 2*h from mul_nonneg (by norm_num) hh.1.le)]) (by norm_num)
    unfold K0
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ Cβ*D*E by positivity),
      show 0 ≤ Kχ*D*E*(4:ℝ)^(49/100 : ℝ)*h^(49/100 : ℝ) by positivity [hh.1]]
  have hPAnn {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/8)) (k : ℕ) :=
    (L k).weakForwardCharge_potential_and_annulus (hn k) (hPair k) (hG k) (hV k) (J k) hD hB
      (hForward k) hh.1 (by linarith only [hh.2.le] : 2*h ≤ 1/4)
  have hPot (k : ℕ) (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      MemLp (RecoveryGradientList.weakPotentialBivector (J k) (fun t _ => t)) 2 ((L k).observationLaw h 2) ∧
        (∫ p,‖RecoveryGradientList.weakPotentialBivector (J k) (fun t _ => t) p‖^2 ∂(L k).observationLaw h 2) ≤
          C0*h^(-1/50 : ℝ) := by
    obtain ⟨⟨hLp,hBnd⟩,_⟩ := hPAnn hh k
    refine ⟨hLp,hBnd.trans ?_⟩
    have hr : (2*h)^(-1/50 : ℝ) ≤ h^(-1/50 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hh.1 (by linarith only [hh.1]) (by norm_num)
    calc
      _ ≤ chargePotentialObservationConstant*D₀*D₀*h^(-1/50 : ℝ)*B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hB
      _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hCPC (Real.rpow_nonneg hh.1.le _)
  have hGrad' (η : ℝ) (hη : 0 < η) (h : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/8)) :
      limsup (fun k => ∫⁻ r,(L k).gradient η r ∂recoveryAverageLaw (2*h)) atTop ≤
        ENNReal.ofReal (C0*h^(49/200 : ℝ)) := by
    refine (hGrad η hη (2*h) ⟨by positivity [hh.1],by linarith only [hh.2]⟩).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show 2*(2*h)=4*h by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hh.1.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCGC (Real.rpow_nonneg hh.1.le _)
  have hCan := actual_weak_clipped_cancellation_bracket_limit n hn ι L J β hβm hBox₂ hC0 hM hMass hPot
    (fun k h hh => (hCut hh (by norm_num : (0:ℝ) < 2) le_rfl k).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hK0C (Real.rpow_nonneg hh.1.le _)))) hGrad'
  refine ⟨C0,hC0,?_,?_⟩
  · intro k h hh
    have he := hDetectorCut (n k) (hn k) (ι k) (L k) (ψ k) (dψ k) (hψm k) (hdψ k) (hψ k) (hψBox k) (hStart k)
      hh.1 (by norm_num : (0:ℝ) < 1) hD hE (hCutEnergy k)
      (fun i hi => ((hTarget k i hi).and (logTime_ae_pos _)).mono fun t ht l hl x hx =>
        ht.1 l ⟨hl.1,hl.2.trans (hU hh (by norm_num) (by norm_num) t ht.2.le)⟩ x hx)
    have hR : Kχ*D*(1*(2*h))^(49/100 : ℝ)*E ≤ C0*h^(49/100 : ℝ) := by
      rw [one_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.1.le]
      have h₂ := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 4)
        (by norm_num : (0:ℝ) ≤ 49/100)
      have he₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
        (show 0 ≤ Kχ*D*E by positivity)) (Real.rpow_nonneg hh.1.le (49/100 : ℝ))
      apply le_trans _ (mul_le_mul_of_nonneg_right hK0C (Real.rpow_nonneg hh.1.le _))
      unfold K0
      nlinarith only [he₂,show 0 ≤ (Cβ*D*(4:ℝ)^(49/100 : ℝ)*E)*h^(49/100 : ℝ) by positivity [hh.1]]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans (ENNReal.ofReal_le_ofReal hR))).trans_eq
      (ENNReal.toReal_ofReal (by positivity [hh.1]))
  · intro η hη
    have hBoxV (k : ℕ) (i : ι k) (t : ℝ) :
        ∀ᵐ x ∂round (n k),0 ≤ β k i t x ∧ β k i t x ≤ 1 :=
      (round_support _).mono (hBox k i t)
    refine actual_weak_short_time_bracket_limit n hn ι L J β hβm hBoxV hBox₂
      (C := C0) (M := M) hC0.le hM hMass hPot ?_ ?_ hCan (η := η) hη
    · intro k h hh
      have hCutR := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hCut hh (by norm_num : (0:ℝ) < 1) (by norm_num) k)).trans_eq
        (ENNReal.toReal_ofReal (by positivity [hh.1]))
      have hDis := (L k).weakClippedField_disagreement_probability_le (hn k) (J k)
        (hβm k) (hdβ k) (hβ k) (hBoxV k) hh.1 (by linarith only [hh.2.le]) hD hW hK0
        (((hMass k).trans_lt ENNReal.ofReal_lt_top).ne) (hVolume k h hh).2 (hVolume k h hh).1 hCutR (hTarget k)
      exact hDis.trans (mul_le_mul_of_nonneg_right hCDC (Real.rpow_nonneg hh.1.le _))
    · intro k h hh
      obtain ⟨_,hAn,hAB⟩ := hPAnn hh k
      obtain ⟨hI,hCost⟩ := (L k).weakClippedField_heat_differenceSq_le (hn k) (J k)
        (hβm k) (hdβ k) (hβ k) (hBoxV k) hh.1 hD (by positivity) (hVolume k h hh).2
        (fun i hi => ((hTarget k i hi).and (logTime_ae_pos _)).mono fun t ht l hl x hx =>
          ht.1 l ⟨hl.1,hl.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hh.2.le ht.2.le,ht.2.le])⟩ x hx)
      refine ⟨hI,hAn,hCost.trans ?_,hAB.trans ?_⟩
      · have hMul : (2*h)^(49/100 : ℝ)*(h^(-1/16 : ℝ))^2 =
            (2:ℝ)^(49/100 : ℝ)*h^(73/200 : ℝ) := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.1.le,← Real.rpow_mul_natCast hh.1.le,
            mul_assoc,← Real.rpow_add hh.1]
          norm_num
        change Cβ*D*(2*h)^(49/100 : ℝ)*(W*(h^(-1/16 : ℝ))^2) ≤ _
        rw [show Cβ*D*(2*h)^(49/100 : ℝ)*(W*(h^(-1/16 : ℝ))^2) =
          Cβ*D*W*((2*h)^(49/100 : ℝ)*(h^(-1/16 : ℝ))^2) by ring,hMul]
        have hC : Cβ*D*(2:ℝ)^(49/100 : ℝ)*W ≤ C0 := hCFC
        rw [← mul_assoc,mul_right_comm (Cβ*D)]
        exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hh.1.le _)
      · have hC : 6*D₀*D₀*B ≤ C0 := hCAC
        change 6*D₀*D₀*h^2*B ≤ _
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)

end YauGap.Recovery
