module

public import Gap.Recovery.RecoveryGradientList

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint
open scoped ENNReal ContDiff

/-- The (M:30) limit for the actual sequence of positive finite-list
log-time brackets. The ambient dimensions and list lengths may both
vary. The displacement upper bound is uniform over fixed tolerances. -/
theorem limsup_recovery_gradient_bracket {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (n : ℕ → ℕ) (hn : ∀ k, 0 < n k) (ι : ℕ → Type*)
    (L : (k : ℕ) → RecoveryGradientList (n k) (ι k))
    (hAmp : ∀ k i, i ∈ (L k).indices →
      ∀ᵐ t ∂logTime (L k).T, ∀ᵐ y ∂(L k).patch i t, (L k).f i y ∈ Icc c C)
    {h η B M E : ℝ} (hh : 0 < h) (hη : 0 < η) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hMass : ∀ k, (L k).mass ≤ ENNReal.ofReal M)
    (hError : ∀ k, (L k).errorAverage c C h ≤ ENNReal.ofReal E)
    (hDisp : ∀ d ∈ Ioo 0 (c/8), ∀ r ∈ Ioc h (2*h),
      limsup (fun k => (L k).displacement d r) atTop ≤ ENNReal.ofReal B) :
    limsup (fun k => ∫⁻ r,(L k).gradient η r ∂recoveryAverageLaw h) atTop ≤ ENNReal.ofReal B := by
  obtain ⟨K,hK,hFinite⟩ := RecoveryGradientList.gradient_fraction_bound hc hC
  let H := 2*K/(h*η^2)*M + K/η^2*E
  have hH₀ : 0 ≤ H := by dsimp [H]; positivity
  let ν := recoveryAverageLaw h
  let _ : IsProbabilityMeasure ν := recoveryAverageLaw_probability hh
  have hν : ∀ᵐ r ∂ν, r ∈ Ioc h (2*h) :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) (ENNReal.ofReal h⁻¹)
  apply limsup_averaged_probability_of_fixed_tolerance ν
    (fun k => ∫⁻ r,(L k).gradient η r ∂ν) (fun d k r => (L k).displacement d r)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (show 0 < c/8 by positivity) hH₀
  · exact fun d _ k => (L k).displacement_measurable d
  · intro d hd k
    filter_upwards [hν] with r hr
    exact ((L k).displacement_le_mass (hn k) d (hh.trans hr.1)).trans (hMass k)
  · exact fun d hd => hν.mono fun r hr => hDisp d hd r hr
  · intro d hd k
    have hd₀ : 0 < d := hd.1
    have ha : 0 ≤ 2*K*d/(h*η^2) := by positivity
    have hb : 0 ≤ K*d/η^2 := by positivity
    refine (hFinite (hn k) (L k) (hAmp k) hh hη hd).trans ?_
    calc
      _ ≤ (∫⁻ r,(L k).displacement d r ∂ν) + ENNReal.ofReal (2*K*d/(h*η^2))*ENNReal.ofReal M
          + ENNReal.ofReal (K*d/η^2)*ENNReal.ofReal E :=
        add_le_add
          (add_le_add_right (mul_le_mul_of_nonneg_left (hMass k) bot_le) _)
          (mul_le_mul_of_nonneg_left (hError k) bot_le)
      _ = _ := by
        rw [add_assoc,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha hM) (mul_nonneg hb hE)]
        congr 2
        dsimp [H]
        ring

end YauGap.Recovery
