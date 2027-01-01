module

public import Gap.Angular.RotationMovement
public import Gap.Angular.SampleCoupling

open MeasureTheory Filter

@[expose] public section

namespace YauGap

variable {Γ H ι : Type*} [Group Γ] [MeasurableSpace Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [Fintype ι]

/-- Independence at the far endpoint collapses a weighted angular movement row
to an average over only the near-endpoint normal label. This result controls
the row by the previously proved density-weighted displacement bound. -/
theorem weightedMovementRow_le
    (L : HalfTimeRotationLaw Γ H) {t : ℝ} (ht : 0 < t)
    (ρ : H → ℝ) (hρ : Measurable ρ) (Λ : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ)
    (r : ℝ) (x : H) (hx : ‖x‖ = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : (∑ i, w i) = 1)
    (ν : ι → H) (hν : ∀ i, ‖ν i‖ = 1) (M : ℝ)
    (hRadial : L.movementAt ρ t (r • x) x ≤ M)
    (hNormal : ∀ i, L.movementAt ρ t (r • x) (ν i) ≤ M) :
    (∫ g, ρ (L.rotation g (r • x)) *
        (∑ i, w i * (‖x - L.rotation g x‖ ^ 2 + ‖ν i - L.rotation g (ν i)‖ ^ 2)) ∂L.law t) ≤ 2*M := by
  classical
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  have hInt (v : H) (hv : ‖v‖ = 1) :
      Integrable (fun g ↦ ρ (L.rotation g (r • x)) * ‖L.rotation g v - v‖^2) (L.law t) := by
    have hmeas : Measurable (fun g ↦ ρ (L.rotation g (r • x)) * ‖L.rotation g v - v‖^2) :=
      (hρ.comp (L.measurable_rotate _)).mul (((L.measurable_rotate v).sub measurable_const).norm.pow_const 2)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Λ * 4) (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ0 _) (sq_nonneg _))]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (L.norm_move_le g hv) 2
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      mul_le_mul (hρΛ (L.rotation g (r • x))) hsq (sq_nonneg _)
        ((hρ0 x).trans (hρΛ x))
  have hsplit :
      (∫ g, ρ (L.rotation g (r • x)) * (∑ i, w i *
        (‖x - L.rotation g x‖^2 + ‖ν i - L.rotation g (ν i)‖^2)) ∂L.law t) =
      ∫ g, (∑ i, w i * (ρ (L.rotation g (r • x)) * ‖L.rotation g x - x‖^2 +
        ρ (L.rotation g (r • x)) * ‖L.rotation g (ν i) - ν i‖^2)) ∂L.law t := by
    apply integral_congr_ae
    filter_upwards [] with g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_sub_rev x, norm_sub_rev (ν i)]
    ring
  let f : ι → Γ → ℝ := fun i g ↦ w i * (ρ (L.rotation g (r • x)) * ‖L.rotation g x - x‖^2 +
        ρ (L.rotation g (r • x)) * ‖L.rotation g (ν i) - ν i‖^2)
  have hfi : ∀ i ∈ Finset.univ, Integrable (f i) (L.law t) := fun i _ ↦
    ((hInt x hx).add (hInt (ν i) (hν i))).const_mul (w i)
  rw [hsplit]
  change (∫ g, ∑ i ∈ Finset.univ, f i g ∂L.law t) ≤ _
  rw [integral_finsetSum Finset.univ hfi]
  calc
    _ = ∑ i, w i * (L.movementAt ρ t (r • x) x + L.movementAt ρ t (r • x) (ν i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      rw [integral_const_mul, integral_add (hInt x hx) (hInt (ν i) (hν i)), HalfTimeRotationLaw.movementAt,
        HalfTimeRotationLaw.movementAt]
    _ ≤ ∑ i, w i * (2*M) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((add_le_add hRadial (hNormal i)).trans_eq (by ring)) (hw i)
    _ = _ := by rw [← Finset.sum_mul, hwSum, one_mul]

/-- Dimension-free movement row bound, at the scale of Lemma 6.1. -/
theorem weightedMovementRow_le_heat
    [MeasurableMul₂ Γ] (L : HalfTimeRotationLaw Γ H) {t : ℝ} (ht : 0 < t)
    (ρ : H → ℝ) (hρ : Measurable ρ) (Λ r K D T : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ) (hK0 : 0 ≤ K) (hD0 : 0 ≤ D)
    (hK : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = |r| →
      (∫ g, ρ (L.rotation g y) ∂L.law u) ≤ K / Real.sqrt u)
    (hD : ∀ u, 0 < u → u ≤ T → ∀ w, ‖w‖ = 1 →
      (∫ g, ‖L.rotation g w - w‖ ^ 2 ∂L.law u) ≤ D * u)
    (htT : t ≤ T) (x : H) (hx : ‖x‖ = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hwSum : (∑ i, w i) = 1)
    (ν : ι → H) (hν : ∀ i, ‖ν i‖ = 1) :
    (∫ g, ρ (L.rotation g (r • x)) *
        (∑ i, w i * (‖x - L.rotation g x‖ ^ 2 + ‖ν i - L.rotation g (ν i)‖ ^ 2)) ∂L.law t) ≤
      120*K*D*Real.sqrt t := by
  have hx' : ‖r • x‖ = |r| := by rw [norm_smul, hx, mul_one, Real.norm_eq_abs]
  have hrow {v : H} (hv : ‖v‖ = 1) :=
    L.movementAt_le hρ Λ |r| K D T hρ0 hρΛ hK0 hD0 hK hD ht htT hx' hv
  calc
    _ ≤ 2 * (60*K*D*Real.sqrt t) :=
      weightedMovementRow_le L ht ρ hρ Λ hρ0 hρΛ r x hx w hw hwSum ν hν _
        (hrow hx) (fun i ↦ hrow (hν i))
    _ = _ := by ring

end YauGap
