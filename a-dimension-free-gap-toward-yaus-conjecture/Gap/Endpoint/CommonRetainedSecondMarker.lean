module

public import Gap.Endpoint.CommonRetainedActivationContext
public import Gap.Endpoint.CommonSecondMarkerBorelJets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- The original second marker constructed on the same retained activation
and same pruned common scales. In particular its joint Borel representatives
are not independently selected phase-dependent fields. -/
theorem CommonOrderObstacleFamily.retained_second_marker
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j : ℕ)
    (I : Finset ℕ) (M : Lp ℝ 2 (weighted ρ))
    (S : ℕ → CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool)))
    {K T δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hT : ∀ i ∈ I,2*T ≤ (S i).U) :
    let ctx i := O.retainedContext j i M (S i)
    let w i (z : ℝ × Amb n) := activationWeight K (ctx i z.1 z.2)
    let C := 3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
    ∃ F : ℕ → ℝ × Amb n → ℝ, ∃ G : ℕ → ℝ × Amb n → Amb n,
      ∃ H : ℕ → ℝ × Amb n → End n, ∃ D : ℕ → ℝ × Amb n → ℝ,
      ∃ W : ℕ → ℝ → Lp ℝ 2 (weighted ρ),
        (∀ i ∈ I, Measurable (F i) ∧ Measurable (G i) ∧ Measurable (H i) ∧ Measurable (D i) ∧
          (∀ z, F i z ∈ Icc 0 1) ∧ StronglyMeasurable (W i) ∧
          (∀ t, ⇑(W i t) =ᵐ[weighted ρ] fun x => w i (t,x)) ∧
          ∀ t, let V := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm (W i t)
            (roundH2Value V =ᵐ[round n] fun x => F i (t,x)) ∧
            (roundH2Gradient V =ᵐ[round n] fun x => G i (t,x)) ∧
            (roundH2Hess V =ᵐ[round n] fun x => H i (t,x)) ∧
            (roundH2D n V =ᵐ[round n] fun x => D i (t,x))) ∧
        (∀ᵐ x ∂round n,
          (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)+F i (t,x)) ∂logTime T) ≤ 2*ENNReal.ofReal C) := by
  intro ctx w C
  have hC : 0 ≤ C := by
    dsimp [C]
    have hl : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hl' : 0 ≤ Real.log ((2^52:ℝ)*8) := Real.log_nonneg (by norm_num)
    positivity
  have hwm (i : ℕ) (hi : i ∈ I) : Measurable (w i) :=
    (activationWeight_smooth K).continuous.measurable.comp (O.retainedContext_measurable j i M (S i))
  have hwB (i : ℕ) (hi : i ∈ I) (z : ℝ × Amb n) : w i z ∈ Icc 0 1 :=
    activationWeight_le_one K _
  have hOver : ∀ᵐ x ∂weighted ρ,
      (∑ i ∈ I,∫⁻ t,ENNReal.ofReal (w i (t,x)) ∂logTime T) ≤ ENNReal.ofReal C := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    have h := common_physical_activation_overlap S I a ctx hK hs hT
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hx
    change _ ≤ ENNReal.ofReal C
    rw [show C = 3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48) from rfl,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
    simpa only [ENNReal.ofReal_ofNat] using h
  obtain ⟨F,G,H,D,W,hFields,hO⟩ := exists_logTime_second_marker_jets hn p pair hs hδ hC I w hwm hwB hOver
  exact ⟨F,G,H,D,W,hFields,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le hO⟩

end YauGap.Endpoint
