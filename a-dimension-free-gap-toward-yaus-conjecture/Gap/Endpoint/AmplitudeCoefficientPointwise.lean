module

public import Gap.Endpoint.MaskBandInterface

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Set Selection
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The (P:12) cutoff error on the good set. Small amplitudes stay small
even when the scalar mask cuts them off. Large amplitudes are ruled out by
the positive tail marker, while only a bounded amplitude range can
contribute to the Lipschitz error in the middle. -/
theorem amplitude_coefficient_pointwise
    {f z F H lo hi a₀ a₁ η ε : ℝ} {L : NNReal} {D₀ : ℝ → V} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hLow : 0 ≤ a₀) (hHigh : hi ≤ a₁)
    (hη₀ : 0 ≤ η) (hη : η ≤ 1/2) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1)
    (hFirst : (1+η)*a₀+ε < lo) (hSecond : η*(2*(hi+1)) ≤ 1/4)
    (hZ : |z| ≤ |f|) (hCenter : a₀ ≤ |f| → |f| ≤ a₁ → z = f)
    (hF : |F-z| ≤ η*|f|+ε) (hH : H ≤ η*|f|) (hFar : a₁ < |f| → 1/2 ≤ H)
    (hζ₁ : ∀ h ≤ 1/4, ζ h = 1) (hζ₀ : ∀ h ≥ 1/2, ζ h = 0) :
    ‖D₀ f-ζ H • D₀ F‖ ≤ (L : ℝ)*(2*η*(hi+1)+ε) := by
  have hRhs : 0 ≤ (L:ℝ)*(2*η*(hi+1)+ε) := by positivity
  by_cases hsmall : |f| < a₀
  · have hLoF : F < lo := by
      have hF' := (abs_le.mp hF).2
      have hz := (le_abs_self z).trans hZ
      have hf := mul_lt_mul_of_pos_left hsmall (by linarith : 0 < 1+η)
      linarith only [hF',hz,hf,hFirst]
    have hLof : f < lo := by
      have h₀ := mul_nonneg hη₀ hLow
      linarith only [le_abs_self f,hsmall,hFirst,hε₀,h₀]
    have hf : D₀ f = 0 := by by_contra! hf; exact (not_le_of_gt hLof) (hSupport f hf).1
    have hFzero : D₀ F = 0 := by by_contra! hg; exact (not_le_of_gt hLoF) (hSupport F hg).1
    simpa only [hf,hFzero,smul_zero,sub_zero,norm_zero] using hRhs
  by_cases hlarge : a₁ < |f|
  · have hf : D₀ f = 0 := by
      by_contra! hf
      obtain ⟨h₁,h₂⟩ := hSupport f hf
      rw [abs_of_nonneg (hLo.le.trans h₁)] at hlarge
      exact (not_le_of_gt hlarge) (h₂.trans hHigh)
    rw [hf,hζ₀ _ (hFar hlarge),zero_smul,sub_zero,norm_zero]
    exact hRhs
  rw [hCenter (not_lt.mp hsmall) (not_lt.mp hlarge)] at hF
  by_cases hzero : D₀ f = 0 ∧ D₀ F = 0
  · simpa only [hzero.1,hzero.2,smul_zero,sub_zero,norm_zero] using hRhs
  have hfRange : |f| ≤ 2*(hi+1) := by
    by_cases hf : D₀ f = 0
    · have hFc : D₀ F ≠ 0 := fun hg => hzero ⟨hf,hg⟩
      obtain ⟨hFlo,hFhi⟩ := hSupport F hFc
      have hfabs : |f| ≤ |F|+|F-f| := by
        calc
          |f| = |F-(F-f)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      rw [abs_of_nonneg (hLo.le.trans hFlo)] at hfabs
      have hb := mul_le_mul_of_nonneg_right hη (abs_nonneg f)
      linarith only [hfabs,hF,hb,hFhi,hε]
    · obtain ⟨hflo,hfhi⟩ := hSupport f hf
      rw [abs_of_nonneg (hLo.le.trans hflo)]
      linarith only [hfhi,hHi]
  have hH' : H ≤ 1/4 := (hH.trans (mul_le_mul_of_nonneg_left hfRange hη₀)).trans hSecond
  have he : |f-F| ≤ 2*η*(hi+1)+ε := by
    rw [abs_sub_comm]
    have h := mul_le_mul_of_nonneg_left hfRange hη₀
    linarith only [hF,h]
  rw [hζ₁ _ hH',one_smul]
  have hLip := hL.dist_le_mul f F
  rw [dist_eq_norm,Real.dist_eq] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- Both scalar conditions in the good-set estimate use the literal
dyadic mask of Section 5. -/
theorem actual_normalized_amplitudeMask {i j : ℕ} (hj : 0 < j) (a : ℝ) :
    let M := amplitudeLevel i
    let f := a/M
    let z := amplitudeMask dyadicAmplitudeCutoff j ((i : ℤ)-1) a/M
    |z| ≤ |f| ∧ ((2:ℝ)^(-(j : ℝ)) ≤ |f| → |f| ≤ (2:ℝ)^(j : ℝ) → z = f) := by
  dsimp only
  by_cases ha : a = 0
  · subst a
    simp [amplitudeMask]
  have hM := amplitudeLevel_pos i
  have hf : 0 < |a|/amplitudeLevel i := div_pos (abs_pos.mpr ha) hM
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hF : |a/amplitudeLevel i| = |a|/amplitudeLevel i := by rw [abs_div,abs_of_pos hM]
  rw [amplitudeMask_formula ha,amplitudeScale_sub_one_eq_level,hF]
  constructor
  · rw [abs_div,abs_mul,abs_of_pos hM]
    have hχ : dyadicAmplitudeCutoff (Real.logb 2 (|a|/amplitudeLevel i)/(j : ℝ)) ≤ 1 :=
      (dyadicAmplitudeCutoff_mem_Icc _).2
    rw [abs_of_nonneg (dyadicAmplitudeCutoff_mem_Icc _).1]
    calc
      _ ≤ |a| * 1 / amplitudeLevel i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (abs_nonneg a)) hM.le
      _ = _ := by rw [mul_one]
  · intro hl hu
    have h₁ : -(j:ℝ) ≤ Real.logb 2 (|a|/amplitudeLevel i) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hf).mpr hl
    have h₂ : Real.logb 2 (|a|/amplitudeLevel i) ≤ j :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hf).mpr hu
    have hχ : |Real.logb 2 (|a|/amplitudeLevel i)/(j : ℝ)| ≤ 1 := by
      rw [abs_le,le_div_iff₀ hj',div_le_iff₀ hj',neg_one_mul,one_mul]
      exact ⟨h₁,h₂⟩
    rw [dyadicAmplitudeCutoff_one hχ,mul_one]

end YauGap.Endpoint
