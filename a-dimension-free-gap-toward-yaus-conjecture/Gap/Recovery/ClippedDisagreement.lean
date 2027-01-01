module

public import Gap.Recovery.ChargeClippedIntegral
public import Gap.Recovery.HeatObservationComposition

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection Moving
open scoped ContDiff Topology

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem radialDetector_norm_ge_of_large {K : ℝ} (hK : 0 < K) {u : V} (hu : K < ‖u‖) :
    K ≤ ‖radialDetector K u‖ := by
  have hnorm : 0 < ‖u‖ := hK.trans hu
  have hS₁ := (stopDerivative_contDiff K).continuous.intervalIntegrable (μ := volume) 0 K
  have hS₂ := (stopDerivative_contDiff K).continuous.intervalIntegrable (μ := volume) K ‖u‖
  have hS : K ≤ stoppedLength K ‖u‖ := by
    have he := intervalIntegral.integral_add_adjacent_intervals hS₁ hS₂
    change stoppedLength K K + (∫ w in K..‖u‖, stopDerivative K w) = stoppedLength K ‖u‖ at he
    rw [stoppedLength_eq_self hK hK.le le_rfl] at he
    have hG := intervalIntegral.integral_nonneg (μ := volume) hu.le (fun w _ => stopDerivative_nonneg K w)
    linarith only [he,hG]
  unfold radialDetector
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (stoppedLength_nonneg_le hnorm.le).1 hnorm.le),
    div_mul_cancel₀ _ hnorm.ne']
  exact hS

/-- The clipped field can disagree with the original only on the cutoff
exception or where the clipped field still has large norm. -/
theorem clipped_disagreement_mass_le (μ : Measure Ω) [IsFiniteMeasure μ]
    {β : Ω → ℝ} {v : Ω → V} {K : ℝ} (hK : 0 < K)
    (hI : Integrable (fun x => ‖β x • radialDetector K (v x)‖^2) μ) :
    let Y := fun x => β x • radialDetector K (v x)
    μ.real {x | v x ≠ Y x} ≤ μ.real {x | β x ≠ 1} + (∫ x, ‖Y x‖^2 ∂μ)/K^2 := by
  let Y := fun x => β x • radialDetector K (v x)
  let B := {x | β x ≠ 1}
  let E := {x | K^2 ≤ ‖Y x‖^2}
  have hSubset : {x | v x ≠ Y x} ⊆ B ∪ E := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Or.inl hb
    have hβx : β x = 1 := not_not.mp hb
    apply Or.inr
    change K^2 ≤ ‖Y x‖^2
    have hlen : K < ‖v x‖ := by
      by_contra! ht
      apply hx
      change v x = β x • radialDetector K (v x)
      rw [hβx,one_smul,radialDetector_eq_self hK ht]
    change K^2 ≤ ‖β x • radialDetector K (v x)‖^2
    rw [hβx,one_smul]
    exact pow_le_pow_left₀ hK.le (radialDetector_norm_ge_of_large hK hlen) 2
  have hMark : μ.real E ≤ (∫ x, ‖Y x‖^2 ∂μ)/K^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hK)).2
    rw [mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hI _
  exact (measureReal_mono hSubset).trans ((measureReal_union_le _ _).trans (add_le_add_right hMark _))

variable {n : ℕ}

/-- The starting cutoff ψ stays equal to one outside the true heat pair
transition cost. This bounds the β-disagreement term of (M:35). -/
theorem observed_cutoff_disagreement_mass_le (hn : 0 < n)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt n)
    {β ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hStart : ∀ᵐ y ∂μ, ψ y = 1)
    (hCut : ∀ x, ‖x‖ = Real.sqrt n → β x ≠ 1 → ψ x = 0)
    {D γ q : ℝ} (hD : 0 ≤ D) (hγ : γ < 1) (hq : 0 < q)
    (hDens : ∀ l > 0, l ≤ q → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-γ)) :
    (heatObservationLaw μ q).real {x | β x ≠ 1} ≤
      (2+2/(1-(2:ℝ)^(-((1-γ)/2)))^2)*D*q^(1-γ)*(∫ x, ‖gradS ψ x‖^2 ∂round n) := by
  let ν := heatObservationLaw μ q
  let _ : IsFiniteMeasure ν := heatObservationLaw_finite hn μ hμ hq
  have hν := heatObservationLaw_support μ q
  let G := fun x => (ψ x-1)^2
  have hG : Continuous G := (hψ.continuous.sub continuous_const).pow 2
  have hAi : {x | β x ≠ 1} ≤ᵐ[ν] {x | 1 ≤ G x} := by
    filter_upwards [hν] with x hx hβx
    change 1 ≤ (ψ x-1)^2
    rw [hCut x hx hβx]
    norm_num
  have hM := ENNReal.toReal_mono (measure_ne_top ν {x | 1 ≤ G x}) (measure_mono_ae hAi)
  have hMG := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := G)
    (Eventually.of_forall fun _ => sq_nonneg _) ((memLp_roundSupport hν hG).integrable (by norm_num)) 1
  rw [one_mul] at hMG
  have hR := round_heat_displacement_trace hn hμ hψ hD hγ hq le_rfl hDens
  have he : (∫ x,G x ∂ν) = ∫ y, ∫ x, kernel n q y x*(ψ x-ψ y)^2 ∂round n ∂μ := by
    rw [heatObservationLaw_integral hn μ hμ hq hG]
    exact integral_congr_ae (hStart.mono fun y hy => by
      simp only [heatApply,ite_eq_right hq.ne',G,hy])
  exact hM.trans (hMG.trans (he.le.trans hR))

end YauGap.Recovery
