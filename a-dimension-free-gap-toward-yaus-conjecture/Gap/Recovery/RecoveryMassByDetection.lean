module

public import Gap.Recovery.RecoveryDetectionLimit
public import Gap.Recovery.RecoveryDetectorIntegral

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped Topology

/-- The M.27 limsup budget suffices in the final detector. Only the
original local corrected tensor and the signed charge errors need
vanish in the input limit. -/
theorem recovery_mass_tendsto_zero_from_detector {b c C P Q : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hC : 0 < C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (mass original negative : ℕ → ℝ) (remainder cutoff : ℝ → ℕ → ℝ)
    (short : ℝ → ℝ → ℕ → ℝ)
    (hMass₀ : ∀ k, 0 ≤ mass k) (hOriginal₀ : ∀ k, 0 ≤ original k)
    (hRemainder₀ : ∀ h k, 0 ≤ remainder h k)
    (hOrg : Tendsto original atTop (𝓝 0)) (hNeg : Tendsto negative atTop (𝓝 0))
    (hRemBound : ∀ h ∈ Ioo 0 (1/8 : ℝ), IsBoundedUnder (· ≤ ·) atTop (remainder h))
    (hRem : ∀ h ∈ Ioo 0 (1/8 : ℝ), limsup (remainder h) atTop ≤ C*h^(49/100 : ℝ))
    (hCut : ∀ h ∈ Ioo 0 (1/8 : ℝ), ∀ k, cutoff h k ≤ C*h^(49/100 : ℝ))
    (hShortBound : ∀ γ ∈ Ioo 0 (1:ℝ), ∀ h ∈ Ioo 0 (1/8 : ℝ),
      IsBoundedUnder (· ≤ ·) atTop (short γ h))
    (hShort : ∀ γ ∈ Ioo 0 (1:ℝ), Tendsto (fun h => limsup (short γ h) atTop) (𝓝[>] 0) (𝓝 0))
    (hDetect : ∀ γ ∈ Ioo 0 (1:ℝ), ∀ h ∈ Ioo 0 (1/8 : ℝ), ∀ᶠ k in atTop,
      c*mass k ≤ b*γ*(Real.sqrt P*Real.sqrt Q)+
        Real.sqrt P*Real.sqrt (2*(original k+remainder h k))+
        c*cutoff h k+c*short γ h k+negative k) :
    Tendsto mass atTop (𝓝 0) := by
  let K := b*(Real.sqrt P*Real.sqrt Q)+2*Real.sqrt P*Real.sqrt C+c*C
  have hK : 0 ≤ K := by unfold K; positivity
  let loss := fun k => Real.sqrt P*Real.sqrt (2*original k)+negative k
  have hLoss : Tendsto loss atTop (𝓝 0) := by
    have hz : Tendsto (fun k => 2*original k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hOrg.const_mul 2
    have h := (Real.continuous_sqrt.tendsto 0).comp hz
    have hm := (h.const_mul (Real.sqrt P)).add hNeg
    simpa only [loss,Function.comp_def,mul_zero,Real.sqrt_zero,add_zero] using hm
  apply tendsto_mass_of_clipped_detection hc hK mass loss short hMass₀ hLoss hShortBound hShort
  intro γ hγ h hh
  let B := C*h^(49/100 : ℝ)
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos hh.1 _)
  have hRem' : ∀ᶠ k in atTop, remainder h k < 2*B :=
    eventually_lt_of_limsup_lt ((hRem h hh).trans_lt (by dsimp [B] at hB ⊢; linarith only [hB])) (hRemBound h hh)
  filter_upwards [hDetect γ hγ h hh,hRem'] with k hk hr
  have hRoot : Real.sqrt (2*(original k+remainder h k)) ≤
      Real.sqrt (2*original k)+2*Real.sqrt C*h^(49/200 : ℝ) := by
    have hA := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_right hr.le (original k))
      (by norm_num : (0:ℝ) ≤ 2))
    refine hA.trans ?_
    rw [mul_add]
    have hDecay : Real.sqrt (2*(2*B)) = 2*Real.sqrt C*h^(49/200 : ℝ) := by
      unfold B
      rw [show 2*(2*(C*h^(49/100 : ℝ)))=4*(C*h^(49/100 : ℝ)) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
        Real.sqrt_mul hC.le,Real.sqrt_eq_rpow (h^(49/100 : ℝ)),← Real.rpow_mul hh.1.le]
      norm_num
      ring
    have hSub : Real.sqrt (2*original k + 2*(2*B)) ≤
        Real.sqrt (2*original k)+Real.sqrt (2*(2*B)) := by
      have h₁ := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hOriginal₀ k)
      have h₂ := mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB.le)
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rw [Real.sq_sqrt (add_nonneg h₁ h₂),add_sq,Real.sq_sqrt h₁,Real.sq_sqrt h₂]
      have hP := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg (2*original k)))
        (Real.sqrt_nonneg (2*(2*B)))
      linarith only [hP]
    exact hSub.trans_eq (congrArg (Real.sqrt (2*original k)+ ·) hDecay)
  have hRB := mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg P)
  have hCut' : c*cutoff h k ≤ (c*C)*h^(49/200 : ℝ) := by
    have hExp : h^(49/100 : ℝ) ≤ h^(49/200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hh.1 (hh.2.le.trans (by norm_num)) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hCut h hh k) hc.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hExp (mul_nonneg hc.le hC.le))
  have hKγ : b*γ*(Real.sqrt P*Real.sqrt Q) ≤ K*γ := by
    have h : b*(Real.sqrt P*Real.sqrt Q) ≤ K := by
      have hN : 0 ≤ 2*Real.sqrt P*Real.sqrt C+c*C := by positivity
      unfold K
      linarith only [hN]
    convert mul_le_mul_of_nonneg_right h hγ.1.le using 1 <;> ring
  have hKh : (Real.sqrt P*(2*Real.sqrt C)+c*C)*h^(49/200 : ℝ) ≤ K*h^(49/200 : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh.1.le _)
    unfold K
    have hN : 0 ≤ b*(Real.sqrt P*Real.sqrt Q) := by positivity
    nlinarith only [hN]
  dsimp only [loss]
  nlinarith only [hk,hRB,hCut',hKγ,hKh]

end YauGap.Recovery
