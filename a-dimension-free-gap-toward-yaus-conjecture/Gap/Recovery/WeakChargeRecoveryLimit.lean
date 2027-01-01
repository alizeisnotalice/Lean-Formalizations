module

public import Gap.Recovery.WeakRecoveryDetectorBracket
public import Gap.Recovery.RecoveryMassByDetection

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint RecoveryGradientList
open scoped ENNReal ContDiff Topology

set_option maxHeartbeats 2000000 in
/-- The physical weak charge-recovery conclusion (M:29) from the exact
short-time probability estimate (M:35), cutoff transport, and the
stated detector budgets (M:25)–(M:27). Each input has one common
stress, one finite list and one physical log-time bracket. -/
theorem actual_weak_charge_recovery_limit
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    [∀ k, MeasurableSpace (ι k)] [∀ k, Countable (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    (A : (k : ℕ) → Amb (n k) → End (n k)) (hPair : ∀ k, SmoothPair (L k).ρ (A k))
    {g : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ}
    (WJ : ∀ k,(L k).WeakRecoveryJets (hn k) (g k))
    (ψ β : (k : ℕ) → ι k → ℝ → Amb (n k) → ℝ)
    (dψ : (k : ℕ) → ι k → ℝ → Amb (n k) → Amb (n k))
    (ε : (k : ℕ) → ι k → ℝ → Measure (Amb (n k)))
    (hgm : ∀ k i, Measurable (Function.uncurry (g k i)))
    (hψm : ∀ k i, Measurable (Function.uncurry (ψ k i)))
    (hβm : ∀ k i, Measurable (Function.uncurry (β k i)))
    (hεm : ∀ k i, Measurable (fun t => (ε k i t).real univ))
    (hdψm : ∀ k i, Measurable (Function.uncurry (dψ k i)))
    (hGB : ∀ k i t, ∃ G B : ℝ, ∀ x, ‖x‖ = Real.sqrt (n k) → |g k i t x| ≤ G ∧ |(L k).ρ x*g k i t x| ≤ B)
    (hψ : ∀ k i t, VolumeHOne (ψ k i t) (dψ k i t))
    (hb : ∀ k i, ContDiff ℝ ∞ ((L k).b i))
    (hSupport : ∀ k i, i ∈ (L k).indices → ∀ᵐ t ∂logTime (L k).T, t ≤ 1 ∧
      (∀ x, ‖x‖ = Real.sqrt (n k) → 0 ≤ ψ k i t x ∧ ψ k i t x ≤ β k i t x ∧ β k i t x ≤ 1) ∧
      (∀ᵐ x ∂round (n k), ψ k i t x ≠ 0 → (L k).b i x = g k i t x))
    (hε : ∀ k i t, IsFiniteMeasure (ε k i t))
    {c C P Q M : ℝ} (hc : 0 < c) (hC : 0 < C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hDom : ∀ k i, i ∈ (L k).indices → ∀ᵐ t ∂logTime (L k).T,
      ENNReal.ofReal c • (L k).patch i t ≤
        (weighted (L k).ρ).withDensity (fun x => ENNReal.ofReal (max (g k i t x) 0)) + ε k i t)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (J neg : ℕ → ℝ) (R : ℝ → ℕ → ℝ)
    (hJ₀ : ∀ k, 0 ≤ J k) (hR₀ : ∀ h k, 0 ≤ R h k) (hNeg₀ : ∀ k, 0 ≤ neg k)
    (hJL : Tendsto J atTop (𝓝 0)) (hNegL : Tendsto neg atTop (𝓝 0))
    (hRBdd : ∀ h ∈ Ioo 0 (1/8 : ℝ), IsBoundedUnder (· ≤ ·) atTop (R h))
    (hRL : ∀ h ∈ Ioo 0 (1/8 : ℝ), limsup (R h) atTop ≤ C*h^(49/100 : ℝ))
    (hArea : ∀ k h, h ∈ Ioo 0 (1/8 : ℝ) →
      (∫⁻ p,ENNReal.ofReal ((L k).detectorArea (β k) p) ∂(L k).detectorLaw h) ≤ ENNReal.ofReal P)
    (hGradient : ∀ k h, h ∈ Ioo 0 (1/8 : ℝ) →
      (∫⁻ p,ENNReal.ofReal ((L k).weakDetectorGradient (dψ k) p) ∂(L k).detectorLaw h) ≤ ENNReal.ofReal Q)
    (hOriginal : ∀ k h, h ∈ Ioo 0 (1/8 : ℝ) →
      (∫⁻ p,ENNReal.ofReal ((L k).detectorOriginal (A k) (β k) p) ∂(L k).detectorLaw h) ≤ ENNReal.ofReal (J k))
    (hRemainder : ∀ k h, h ∈ Ioo 0 (1/8 : ℝ) →
      (∫⁻ p,ENNReal.ofReal (weakDetectorRemainder (WJ k) (A k) p) ∂(L k).detectorLaw h) ≤ ENNReal.ofReal (R h k))
    (hNegative : ∀ k, recoveryBracket (L k).indices (L k).weight (L k).T (fun i t =>
      ENNReal.ofReal ((ε k i t).real univ+∫ y,max (-g k i t y) 0 ∂weighted (L k).ρ)) ≤ ENNReal.ofReal (neg k))
    (hCut : ∀ k h, h ∈ Ioo 0 (1/8 : ℝ) →
      ((L k).observationLaw h 1).real (RecoveryGradientList.detectorCutoffBad (ψ k)) ≤ C*h^(49/100 : ℝ))
    (hShort : ∀ γ ∈ Ioo 0 (1:ℝ), Tendsto (fun h => limsup (fun k =>
      ((L k).observationLaw h 1).real (weakDetectorFieldBad (WJ k) γ)) atTop)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun k => (L k).mass) atTop (𝓝 0) := by
  obtain ⟨K,hK,hDetect⟩ := actual_weak_detector_bracket_budget
  let m := fun k => (L k).mass.toReal
  let cutoff := fun h k => ((L k).observationLaw h 1).real (RecoveryGradientList.detectorCutoffBad (ψ k))
  let short := fun γ h k =>
    ((L k).observationLaw h 1).real (weakDetectorFieldBad (WJ k) γ)
  have hFinite (k : ℕ) : (L k).mass ≠ (⊤ : ℝ≥0∞) := ((hMass k).trans_lt ENNReal.ofReal_lt_top).ne
  have hδ : Tendsto m atTop (𝓝 0) := by
    refine recovery_mass_tendsto_zero_from_detector (b := 2*K) (mul_nonneg (by norm_num) hK) hc hC hP hQ
      m J neg R cutoff short (fun _ => ENNReal.toReal_nonneg) hJ₀ hR₀ hJL hNegL hRBdd hRL
      (fun h hh k => hCut k h hh) ?_ hShort ?_
    · intro γ hγ h hh
      refine isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun k => ?_)
      have he := (L k).observationLaw_univ (hn k) hh.1 (by norm_num : (0:ℝ) < 1)
      have hle : (L k).observationLaw h 1 (weakDetectorFieldBad (WJ k) γ) ≤
        ENNReal.ofReal M := (measure_mono (subset_univ _)).trans (he.le.trans (hMass k))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)
    · intro γ hγ h hh
      filter_upwards [] with k
      let N := (L k).observationLaw h 1
      let _ : IsFiniteMeasure N :=
        ⟨((L k).observationLaw_univ (hn k) hh.1 (by norm_num : (0:ℝ) < 1)).trans_lt (lt_top_iff_ne_top.2 (hFinite k))⟩
      have hE₀ : 0 ≤ c*cutoff h k+c*short γ h k+neg k :=
        add_nonneg (add_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg)
          (mul_nonneg hc.le ENNReal.toReal_nonneg)) (hNeg₀ k)
      have hm := hDetect (hn k) (L k) (hPair k) (WJ k) (ψ k) (β k) (dψ k) (ε k)
        (hgm k) (hψm k) (hβm k) (hGB k) (hψ k) (hb k) (hSupport k) (hε k) hh.1 hγ.1 hc.le (hDom k)
        ((L k).detectorArea_measurable (hβm k)) ((L k).weakDetectorGradient_measurable (hdψm k))
        ((L k).detectorOriginal_measurable (hPair k) (hβm k)) ((L k).weakDetectorRemainder_measurable (WJ k) (hPair k) (hgm k))
        (weakDetectorLoss_measurable (WJ k) (hgm k) (hψm k) (hεm k) c γ)
        (E := c*cutoff h k+c*short γ h k+neg k) hP hQ (hJ₀ k) (hR₀ h k) hE₀
        (hArea k h hh) (hGradient k h hh) (hOriginal k h hh) (hRemainder k h hh) ?_
      · change _ ≤ 2*K*γ*(Real.sqrt P*Real.sqrt Q)+Real.sqrt P*Real.sqrt (2*(J k+R h k))+
          c*cutoff h k+c*short γ h k+neg k
        have hh₀ : 0 ≤ 2*K*γ*(Real.sqrt P*Real.sqrt Q)+Real.sqrt P*Real.sqrt (2*(J k+R h k))+
            (c*cutoff h k+c*short γ h k+neg k) :=
          add_nonneg (add_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hγ.1.le)
              (mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg Q)))
            (mul_nonneg (Real.sqrt_nonneg P) (Real.sqrt_nonneg _))) hE₀
        have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hh₀] at hReal
        linarith only [hReal]
      · rw [weakDetectorLoss_lintegral (WJ k) γ hh.1 hc.le (hgm k) (hψm k) (hεm k)]
        have hb : 0 ≤ c*cutoff h k := mul_nonneg hc.le ENNReal.toReal_nonneg
        have hs : 0 ≤ c*short γ h k := mul_nonneg hc.le ENNReal.toReal_nonneg
        rw [ENNReal.ofReal_add (add_nonneg hb hs) (hNeg₀ k),ENNReal.ofReal_add hb hs,
          ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul hc.le]
        change _ ≤ ENNReal.ofReal c*ENNReal.ofReal ((N (RecoveryGradientList.detectorCutoffBad (ψ k))).toReal)+
          ENNReal.ofReal c*ENNReal.ofReal ((N (weakDetectorFieldBad (WJ k) γ)).toReal)+
          ENNReal.ofReal (neg k)
        rw [ENNReal.ofReal_toReal (measure_ne_top N _),ENNReal.ofReal_toReal (measure_ne_top N _)]
        exact add_le_add_right (hNegative k) _
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp hδ
  have he : (fun k => ENNReal.ofReal (m k)) = fun k => (L k).mass := by
    funext k
    exact ENNReal.ofReal_toReal (hFinite k)
  rw [← he]
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using h

end YauGap.Recovery
