module

public import Gap.Recovery.RecoveryBracketCancellation

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory
open scoped Topology

/-- The three errors of the stopped-field cancellation, with the
paper's choices for the clip radius and the heat exponents. -/
def clippedCancellationDecay (C h : ℝ) : ℝ :=
  10*C*h^(17/400 : ℝ)+4*C*h^(73/400 : ℝ)+Real.sqrt (2*C*C)*h^(9/80 : ℝ)

theorem clippedCancellationDecay_tendsto (C : ℝ) :
    Tendsto (clippedCancellationDecay C) (𝓝 0) (𝓝 0) := by
  have hp (p : ℝ) (hp : 0 < p) : Tendsto (fun h : ℝ => h^p) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  have hA := (hp (17/400 : ℝ) (by norm_num)).const_mul (10*C)
  have hB := (hp (73/400 : ℝ) (by norm_num)).const_mul (4*C)
  have hC := (hp (9/80 : ℝ) (by norm_num)).const_mul (Real.sqrt (2*C*C))
  have h := (hA.add hB).add hC
  rw [mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  exact h

/-- Taking the input limit in the actual cancellation bound gives
the explicit error exponents used for (M:36). -/
theorem limsup_clipped_cancellation_bound {C M ε h : ℝ} (hC : 0 < C) (hε : 0 ≤ ε) (hh : 0 < h)
    (P mass bad potential : ℕ → ℝ)
    (hMass : ∀ k, mass k ≤ M)
    (hBad : limsup bad atTop ≤ C*h^(49/200 : ℝ))
    (hBadBound : IsBoundedUnder (· ≤ ·) atTop bad) (hBad₀ : ∀ k, 0 ≤ bad k)
    (hPotential : ∀ᶠ k in atTop, potential k ≤ C*h^(-1/50 : ℝ))
    (hP₀ : ∀ k, 0 ≤ P k)
    (hP : ∀ k, P k ≤ ε*mass k + (10/(h^(-1/16 : ℝ)))*potential k +
      (2*h^(-1/16 : ℝ))*bad k + Real.sqrt (bad k)*Real.sqrt (potential k)) :
    limsup P atTop ≤ ε*M+clippedCancellationDecay C h := by
  let A := C*h^(49/200 : ℝ)
  let B := C*h^(-1/50 : ℝ)
  let K := h^(-1/16 : ℝ)
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hh _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := Real.rpow_pos_of_pos hh _
  have hBadCo : IsCoboundedUnder (· ≤ ·) atTop bad :=
    IsCoboundedUnder.of_frequently_ge (Frequently.of_forall hBad₀)
  have hSmall : ∀ᶠ k in atTop, bad k < 2*A :=
    eventually_lt_of_limsup_lt (hBad.trans_lt (by dsimp [A] at *; linarith only [hA])) hBadBound
  have hPCo : IsCoboundedUnder (· ≤ ·) atTop P :=
    IsCoboundedUnder.of_frequently_ge (Frequently.of_forall hP₀)
  apply limsup_le_of_le hPCo
  filter_upwards [hSmall,hPotential] with k hk hpk
  calc
    P k ≤ ε*M + (10/K)*B + (2*K)*(2*A) + Real.sqrt (2*A)*Real.sqrt B := by
      exact (hP k).trans (by
        gcongr
        exact hMass k)
    _ = ε*M+clippedCancellationDecay C h := by
      dsimp only [A,B,K,clippedCancellationDecay]
      have hR₁ : (10/h^(-1/16 : ℝ))*(C*h^(-1/50 : ℝ)) = 10*C*h^(17/400 : ℝ) := by
        rw [show (-1/16 : ℝ) = -(1/16 : ℝ) by ring,Real.rpow_neg hh.le]
        simp only [div_inv_eq_mul]
        rw [show (10*h^(1/16 : ℝ))*(C*h^(-1/50 : ℝ)) =
          10*C*(h^(1/16 : ℝ)*h^(-1/50 : ℝ)) by ring,← Real.rpow_add hh]
        norm_num
      have hR₂ : (2*h^(-1/16 : ℝ))*(2*(C*h^(49/200 : ℝ))) = 4*C*h^(73/400 : ℝ) := by
        rw [show (2*h^(-1/16 : ℝ))*(2*(C*h^(49/200 : ℝ))) =
          4*C*(h^(-1/16 : ℝ)*h^(49/200 : ℝ)) by ring,← Real.rpow_add hh]
        norm_num
      have hR₃ : Real.sqrt (2*(C*h^(49/200 : ℝ)))*Real.sqrt (C*h^(-1/50 : ℝ)) =
          Real.sqrt (2*C*C)*h^(9/80 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*(C*h^(49/200 : ℝ))),
          show 2*(C*h^(49/200 : ℝ))*(C*h^(-1/50 : ℝ)) =
            (2*C*C)*(h^(49/200 : ℝ)*h^(-1/50 : ℝ)) by ring,
          ← Real.rpow_add hh, Real.sqrt_mul (by positivity : 0 ≤ 2*C*C)]
        conv_lhs => rw [Real.sqrt_eq_rpow (h ^ _),← Real.rpow_mul hh.le]
        norm_num
      rw [hR₁,hR₂,hR₃]
      ring

/-- The order of limits for (M:36). The fixed threshold is sent
to zero after the input limit and the scale estimate. -/
theorem tendsto_limsup_clipped_cancellation {C M : ℝ} (hM : 0 ≤ M)
    (P : ℝ → ℕ → ℝ) (hPos : ∀ h k, 0 ≤ P h k)
    (hPBound : ∀ h ∈ Ioo 0 (1/8 : ℝ), IsBoundedUnder (· ≤ ·) atTop (P h))
    (hBound : ∀ ε ∈ Ioo 0 (1/2 : ℝ), ∀ h ∈ Ioo 0 (1/8 : ℝ),
      limsup (P h) atTop ≤ ε*M+clippedCancellationDecay C h) :
    Tendsto (fun h => limsup (P h) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hPosTime : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hUpperTime : ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1/8 :=
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) (gt_mem_nhds (by norm_num))
  have hRight : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 (1/8 : ℝ) := hPosTime.and hUpperTime
  apply tendsto_order.2
  refine ⟨?_,?_⟩
  · intro a ha
    exact hRight.mono fun h hh => ha.trans_le
      (le_limsup_of_le (hPBound h hh) (fun b hb => by
        obtain ⟨k,hk⟩ := hb.exists
        exact (hPos h k).trans hk))
  · intro b hb
    let ε := min (1/4) (b/(4*(M+1)))
    have hε : ε ∈ Ioo 0 (1/2 : ℝ) := ⟨lt_min (by norm_num) (div_pos hb (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    have hεB : ε*M ≤ b/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*(M+1))).1 (min_le_right (1/4) (b/(4*(M+1))))
      linarith only [h, hε.1.le]
    have hSmall : ∀ᶠ h in 𝓝[>] (0:ℝ), clippedCancellationDecay C h < b/2 :=
      ((clippedCancellationDecay_tendsto C).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by positivity))
    filter_upwards [hSmall,hRight] with h hSmall hRight
    exact (hBound ε hε h hRight).trans_lt (by linarith only [hεB,hSmall,hb])

end YauGap.Recovery
