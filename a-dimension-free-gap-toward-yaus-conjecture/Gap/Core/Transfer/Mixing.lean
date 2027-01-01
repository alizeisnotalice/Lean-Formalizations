module
public import Gap.Core.Transfer.Current
public import Gap.Geometry.RoundRoughSemigroup

/-! # Fisher estimates under arbitrary positive averaging -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem average_cs {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ a x ∧ 0 ≤ b x ∧ (c x)^2 ≤ a x*b x) :
    (∫ x, c x ∂μ)^2 ≤ (∫ x, a x ∂μ)*(∫ x, b x ∂μ) := by
  have hp (t : ℝ) : 0 ≤ (∫ x, a x ∂μ)*(t*t) + (2*(∫ x, c x ∂μ))*t + ∫ x, b x ∂μ := by
    have hi : Integrable (fun x => a x*(t*t)+2*c x*t) μ :=
      (ha.mul_const _).add ((hc.const_mul 2).mul_const t)
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,← integral_add
      (ha.mul_const _) ((hc.const_mul 2).mul_const t),← integral_add hi hb]
    apply integral_nonneg_of_ae
    filter_upwards [h] with x hx
    obtain ⟨h1,h2,h3⟩ := hx
    rcases h1.eq_or_lt with h0|hpos
    · rw [← h0,zero_mul] at h3
      have hc0 : c x = 0 := by nlinarith
      simp only [← h0,hc0,zero_mul,mul_zero,add_zero,zero_add]
      exact h2
    · apply nonneg_of_mul_nonneg_right _ hpos
      linarith only [sq_nonneg (a x*t+c x),h3]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

theorem rotation_marginal (hn : 0 < n) (t : NNReal) :
    MeasurePreserving (fun z : Amb n × TensorRotationGroup n => (z.2 : End n) z.1)
      ((round n).prod (tensorHeatLaw n hn t)) (round n) := by
  let action := fun (g : TensorRotationGroup n) (x : Amb n) => (g : End n) x
  have hm : Measurable (Function.uncurry action) :=
    ((continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd).measurable
  have hs := (MeasurePreserving.id (tensorHeatLaw n hn t)).skew_product hm
    (ae_of_all _ fun g => (measurePreserving_unitary_round g).map_eq)
  exact measurePreserving_snd.comp (hs.comp Measure.measurePreserving_swap)

theorem scalar_cost (hn : 0 < n) (t : NNReal) (hf : Cost (round n) f K) :
    Cost (round n) (scalarRotationHeat hn t f) K := by
  have h := rotation_marginal hn t
  have hi := h.integrable_comp_of_integrable hf.int
  refine ⟨hi.integral_prod_left,?_⟩
  apply le_trans _ hf.le
  apply le_of_eq
  exact (integral_prod _ hi).symm.trans
    ((integral_map h.measurable.aemeasurable (hf.int.aestronglyMeasurable.mono_measure h.map_eq.le)).symm.trans
      (by rw [h.map_eq]))

end YauGap.Transfer
