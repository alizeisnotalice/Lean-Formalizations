module

public import Gap.Angular.RoundRotationPairs

open Metric MeasureTheory Filter

@[expose] public section

namespace YauGap.RoundNormal

variable {Γ H ι : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [FiniteDimensional ℝ H] [Nontrivial H] [Fintype ι]

local notation "S" => sphere (0 : H) 1

omit [FiniteDimensional ℝ H] [Nontrivial H] in
theorem move_row_le_heat
    (L : HalfTimeRotationLaw Γ H) {t : ℝ} (ht : 0 < t)
    (ρ : H → ℝ) (hρ : Measurable ρ) (Λ r K D T : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ) (hK0 : 0 ≤ K) (hD0 : 0 ≤ D)
    (hK : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = |r| →
      (∫ g, ρ (L.rotation g y) ∂L.law u) ≤ K / Real.sqrt u)
    (hD : ∀ u, 0 < u → u ≤ T → ∀ w, ‖w‖ = 1 →
      (∫ g, ‖L.rotation g w - w‖ ^ 2 ∂L.law u) ≤ D * u)
    (htT : t ≤ T) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ inner ℝ x.val (ν x i) = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1) (x : S) :
    (∫ g, ρ (r • (L.roundRotation g x).val) * move L p ν hν (x,g) ∂L.law t) ≤
      120*K*D*Real.sqrt t := by
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  have hx : ‖x.val‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using x.property
  have hνx : ∀ i, ‖ν x i‖ = 1 := fun i ↦ (hν x i).1
  let upper : Γ → ℝ := fun g ↦ ρ (L.rotation g (r • x.val)) *
    (∑ i, p x i * (‖x.val - L.rotation g x.val‖ ^ 2 + ‖ν x i - L.rotation g (ν x i)‖ ^ 2))
  have hmeas : Measurable upper := by
    apply (hρ.comp (L.measurable_rotate (r • x.val))).mul
    apply Finset.measurable_sum
    intro i _
    have hm₁ : Measurable (fun g ↦ ‖x.val - L.rotation g x.val‖^2) :=
      (measurable_const.sub (L.measurable_rotate x.val)).norm.pow_const (2 : ℕ)
    have hm₂ : Measurable (fun g ↦ ‖ν x i - L.rotation g (ν x i)‖^2) :=
      (measurable_const.sub (L.measurable_rotate (ν x i))).norm.pow_const (2 : ℕ)
    exact measurable_const.mul (hm₁.add hm₂)
  have hub (g : Γ) : 0 ≤ upper g ∧ upper g ≤ 8 * Λ := by
    have hsum : (∑ i, p x i * (‖x.val - L.rotation g x.val‖ ^ 2 +
        ‖ν x i - L.rotation g (ν x i)‖ ^ 2)) ≤ 8 := by
      calc
        _ ≤ ∑ i, p x i * 8 := Finset.sum_le_sum fun i _ ↦ by
          have h₁ := L.norm_move_le g hx
          have h₂ := L.norm_move_le g (hνx i)
          rw [norm_sub_rev (x.val), norm_sub_rev (ν x i)]
          apply mul_le_mul_of_nonneg_left _ (hp x i)
          nlinarith [norm_nonneg (L.rotation g x.val - x.val), norm_nonneg (L.rotation g (ν x i) - ν x i)]
        _ = _ := by rw [← Finset.sum_mul, hpMass, one_mul]
    have hsum0 : 0 ≤ ∑ i, p x i * (‖x.val - L.rotation g x.val‖ ^ 2 +
        ‖ν x i - L.rotation g (ν x i)‖ ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp x i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine ⟨mul_nonneg (hρ0 _) hsum0, ?_⟩
    exact (mul_le_mul (hρΛ _) hsum hsum0 ((hρ0 (r • x.val)).trans (hρΛ (r • x.val)))).trans_eq (mul_comm _ _)
  have hI := Integrable.of_bound (μ := L.law t) hmeas.aestronglyMeasurable (8 * Λ)
    (Eventually.of_forall fun g ↦ by rw [Real.norm_of_nonneg (hub g).1]; exact (hub g).2)
  have hbound := integral_mono_of_nonneg (μ := L.law t)
    (f := fun g ↦ ρ (r • (L.roundRotation g x).val) * move L p ν hν (x,g))
    (Eventually.of_forall fun g ↦ mul_nonneg (hρ0 _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hp x i) (hp (L.roundRotation g x) j)) (AngleSample.movement_nonneg _)))
    hI (Eventually.of_forall fun g ↦ by
      unfold upper
      simp only [roundRotation_val, map_smul]
      exact mul_le_mul_of_nonneg_left (move_le_left L p ν hν hp hpMass x g) (hρ0 _))
  exact hbound.trans (weightedMovementRow_le_heat L ht ρ hρ Λ r K D T hρ0 hρΛ hK0 hD0 hK hD htT
    x.val hx (p x) (hp x) (hpMass x) (ν x) hνx)

/-- The probability rotation measure weighted at both points by the ambient
density evaluated on the sphere of radius `r`. -/
noncomputable def pairMeasure (L : HalfTimeRotationLaw Γ H) (ρ : H → ℝ) (r t : ℝ) : Measure (S × Γ) :=
  weightedRotationMeasure (Rotation.sphericalProbability H) (L.law t)
    (fun g x ↦ L.roundRotation g x) (fun x ↦ ρ (r • x.val))

/-- The angular comparison on the genuine round sphere. The hypotheses on
the rotation law encode the coordinate first moment, convolution, inversion
and the heat density bound. Integrability of the displayed pairings is kept
explicit in this theorem. -/
theorem angular_comparison_round
    (L : HalfTimeRotationLaw Γ H) (inv : Γ ≃ᵐ Γ) {t : ℝ} (ht : 0 < t)
    (hinv : MeasurePreserving inv (L.law t) (L.law t))
    (hInv : ∀ g, L.rotation (inv g) = (L.rotation g).symm)
    (ρ : H → ℝ) (hρ : Measurable ρ) (Λ r K D T : ℝ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ) (hK0 : 0 ≤ K) (hD0 : 0 ≤ D)
    (hK : ∀ u, 0 < u → u ≤ T → ∀ y, ‖y‖ = |r| →
      (∫ g, ρ (L.rotation g y) ∂L.law u) ≤ K / Real.sqrt u)
    (hD : ∀ u, 0 < u → u ≤ T → ∀ w, ‖w‖ = 1 →
      (∫ g, ‖L.rotation g w - w‖ ^ 2 ∂L.law u) ≤ D * u)
    (htT : t ≤ T) (p : S → ι → ℝ) (ν : S → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ inner ℝ x.val (ν x i) = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1)
    (F G : S → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFR : Integrable (fun x : S ↦ ρ (r • x.val) * F x ^ 2) (Rotation.sphericalProbability H))
    (hGR : Integrable (fun x : S ↦ ρ (r • x.val) * G x ^ 2) (Rotation.sphericalProbability H))
    (hExt : Integrable (fun a : S × Γ ↦ F a.1 * G (L.roundRotation a.2 a.1) *
      exteriorAngle L p ν hν a) (pairMeasure L ρ r t))
    (hRot : Integrable (fun a : S × Γ ↦ F a.1 * G (L.roundRotation a.2 a.1) *
      rotationAngle L p ν hν a) (pairMeasure L ρ r t))
    (hFM : MemLp (fun a : S × Γ ↦ F a.1 * Real.sqrt (move L p ν hν a)) 2 (pairMeasure L ρ r t))
    (hGM : MemLp (fun a : S × Γ ↦ G (L.roundRotation a.2 a.1) * Real.sqrt (move L p ν hν a))
      2 (pairMeasure L ρ r t))
    (hFProd : Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
      (F a.1 ^ 2 * move L p ν hν a)) ((Rotation.sphericalProbability H).prod (L.law t)))
    (hGProd : Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
     (G a.1 ^ 2 * move L p ν hν a)) ((Rotation.sphericalProbability H).prod (L.law t)))
    (hGProdR : Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
     (G (L.roundRotation a.2 a.1) ^ 2 * move L p ν hν a)) ((Rotation.sphericalProbability H).prod (L.law t))) :
    (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * exteriorAngle L p ν hν a ∂pairMeasure L ρ r t) ≤
      2 * (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * rotationAngle L p ν hν a ∂pairMeasure L ρ r t) +
      960*K*D*Real.sqrt t *
        Real.sqrt (∫ x : S, ρ (r • x.val) * F x ^ 2 ∂Rotation.sphericalProbability H) *
        Real.sqrt (∫ x : S, ρ (r • x.val) * G x ^ 2 ∂Rotation.sphericalProbability H) := by
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  let ω := Rotation.sphericalProbability H
  let μ := pairMeasure L ρ r t
  let ρS : S → ℝ := fun x ↦ ρ (r • x.val)
  let E := move L p ν hν
  let C := 120*K*D*Real.sqrt t
  let U := Real.sqrt (∫ x, ρS x * F x ^ 2 ∂ω)
  let V := Real.sqrt (∫ x, ρS x * G x ^ 2 ∂ω)
  have hmρ : Measurable ρS := hρ.comp (measurable_subtypeVal.const_smul r)
  have hρS (x : S) : 0 ≤ ρS x := hρ0 _
  have hC : 0 ≤ C := by unfold C; positivity
  have hE (a : S × Γ) : 0 ≤ E a := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (hp a.1 i) (hp (L.roundRotation a.2 a.1) j)) (AngleSample.movement_nonneg _)
  have hrow (x : S) : (∫ g, ρS (L.roundRotation g x) * E (x,g) ∂L.law t) ≤ C :=
    move_row_le_heat L ht ρ hρ Λ r K D T hρ0 hρΛ hK0 hD0 hK hD htT p ν hν hp hpMass x
  have hleft (Z : S → ℝ) (hZR : Integrable (fun x ↦ ρS x * Z x ^ 2) ω)
      (hZp : Integrable (fun a : S × Γ ↦ (ρS a.1 * ρS (L.roundRotation a.2 a.1)) *
        (Z a.1 ^ 2 * E a)) (ω.prod (L.law t))) :
      (∫ a, Z a.1 ^ 2 * E a ∂μ) ≤ C * ∫ x, ρS x * Z x ^ 2 ∂ω :=
    weightedRotation_left_moment_le ω (L.law t) _ ρS hmρ (roundRotation_measurable L) hρS E Z C
      (Eventually.of_forall hrow) hZR hZp
  have hback (g : Γ) (x : S) : L.roundRotation (inv g) (L.roundRotation g x) = x := by
    apply Subtype.ext
    rw [roundRotation_val, roundRotation_val, hInv, LinearIsometryEquiv.symm_apply_apply]
  have hInvE (x : S) (g : Γ) : E (L.roundRotation g x, inv g) = E (x,g) :=
    move_reversal L p ν hν x g (inv g) (hInv g)
  have hright : (∫ a, G (L.roundRotation a.2 a.1) ^ 2 * E a ∂μ) = ∫ a, G a.1 ^ 2 * E a ∂μ :=
    weightedRotation_right_moment_eq_left ω (L.law t) L.roundRotation inv
      (measurePreserving_roundRotation L) hinv hback ρS hmρ hρS (roundRotation_measurable L)
      E hInvE G hGProd hGProdR
  have hFL : (∫ a, (F a.1 * Real.sqrt (E a))^2 ∂μ) ≤ C * U^2 := by
    simp_rw [mul_pow, Real.sq_sqrt (hE _)]
    rw [show U^2 = ∫ x, ρS x * F x ^ 2 ∂ω from Real.sq_sqrt (integral_nonneg
      fun x ↦ mul_nonneg (hρS x) (sq_nonneg _))]
    exact hleft F hFR hFProd
  have hGL : (∫ a, (G (L.roundRotation a.2 a.1) * Real.sqrt (E a))^2 ∂μ) ≤ C * V^2 := by
    simp_rw [mul_pow, Real.sq_sqrt (hE _)]
    rw [hright, show V^2 = ∫ x, ρS x * G x ^ 2 ∂ω from Real.sq_sqrt (integral_nonneg
      fun x ↦ mul_nonneg (hρS x) (sq_nonneg _))]
    exact hleft G hGR hGProd
  have hh := integral_angular_comparison μ (fun a ↦ F a.1) (fun a ↦ G (L.roundRotation a.2 a.1))
    (rotationAngle L p ν hν) (exteriorAngle L p ν hν) E C U V hC
    (by unfold U; positivity) (by unfold V; positivity)
    (Eventually.of_forall fun a ↦ hF0 a.1) (Eventually.of_forall fun a ↦ hG0 (L.roundRotation a.2 a.1))
    (Eventually.of_forall hE)
    (Eventually.of_forall fun a ↦ independentAverage_angle_le (p a.1) (p (L.roundRotation a.2 a.1))
      (angleSample L ν hν a.1 a.2) (hp a.1) (hp (L.roundRotation a.2 a.1)))
    hRot hExt hFM hGM hFL hGL
  simpa only [C, U, V, μ, ρS, ω, show (8 : ℝ) * (120*K*D*Real.sqrt t) =
    960*K*D*Real.sqrt t by ring] using hh

end YauGap.RoundNormal
