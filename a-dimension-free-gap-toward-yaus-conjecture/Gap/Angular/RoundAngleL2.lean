module

public import Gap.Angular.RoundAngleIntegrability

open Metric MeasureTheory Filter Function

@[expose] public section

namespace YauGap.RoundNormal

variable {Γ H ι : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [FiniteDimensional ℝ H] [Nontrivial H] [Fintype ι]

local notation "S" => sphere (0 : H) 1
local notation "ω" => Rotation.sphericalProbability H

omit [MeasurableMul₂ Γ] in
/-- Reversal sends the unweighted product measure to itself. -/
theorem round_rotation_reversal_measurePreserving
    (L : HalfTimeRotationLaw Γ H) (t : ℝ) (ht : 0 < t) (inv : Γ ≃ᵐ Γ)
    (hinv : MeasurePreserving inv (L.law t) (L.law t)) :
    MeasurePreserving (fun a : S × Γ ↦ (L.roundRotation a.2 a.1, inv a.2))
      ((ω).prod (L.law t)) ((ω).prod (L.law t)) := by
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  have hm : Measurable (Function.uncurry (fun g x ↦ L.roundRotation g x)) :=
    (roundRotation_measurable L).comp measurable_swap
  have hskew := hinv.skew_product hm (Eventually.of_forall fun g ↦ (measurePreserving_roundRotation L g).map_eq)
  exact Measure.measurePreserving_swap.comp (hskew.comp Measure.measurePreserving_swap)

omit [MeasurableMul₂ Γ] [SecondCountableTopology H] [Nontrivial H] in
/-- Testing `L¹` on the joint law is testing with its exact endpoint densities
on the unweighted product. -/
theorem integrable_pairMeasure_iff (L : HalfTimeRotationLaw Γ H) (ρ : H → ℝ) (r t : ℝ)
    (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {f : S × Γ → ℝ} :
    Integrable f (pairMeasure L ρ r t) ↔
      Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) * f a)
        ((ω).prod (L.law t)) := by
  let ρS : S → ℝ := fun x ↦ ρ (r • x.val)
  have hm : Measurable ρS := hρ.comp (measurable_subtypeVal.const_smul r)
  have hm' : Measurable (fun a : S × Γ ↦ ENNReal.ofReal (ρS a.1 * ρS (L.roundRotation a.2 a.1))) :=
    ((hm.comp measurable_fst).mul (hm.comp (roundRotation_measurable L))).ennreal_ofReal
  unfold pairMeasure weightedRotationMeasure
  change Integrable f (((ω).prod (L.law t)).withDensity
    (fun a : S × Γ ↦ ENNReal.ofReal (ρS a.1 * ρS (L.roundRotation a.2 a.1)))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul' hm' (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [] with a
  rw [ENNReal.toReal_ofReal (mul_nonneg (hρ0 (r • a.1.val)) (hρ0 (r • (L.roundRotation a.2 a.1).val))),
    smul_eq_mul]

omit [MeasurableMul₂ Γ] [SecondCountableTopology H] [Nontrivial H] in
/-- Integrability of any bounded measurable multiplier against a squared
left charge of finite weighted mass. -/
theorem weighted_left_square_integrable (L : HalfTimeRotationLaw Γ H) {t : ℝ} (ht : 0 < t)
    (ρ : H → ℝ) (r Λ : ℝ) (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ)
    (F : S → ℝ) (hmF : Measurable F) (hMass : Integrable (fun x : S ↦ ρ (r • x.val) * F x^2) ω)
    (f : S × Γ → ℝ) (hmf : Measurable f) (M : ℝ) (hf : ∀ a, |f a| ≤ M) :
    Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
      (F a.1^2 * f a)) ((ω).prod (L.law t)) := by
  have : IsProbabilityMeasure (L.law t) := L.probability t ht
  let ρS : S → ℝ := fun x ↦ ρ (r • x.val)
  have hm : Measurable ρS := hρ.comp (measurable_subtypeVal.const_smul r)
  have hb := (hMass.comp_fst (L.law t)).const_mul (Λ * M)
  apply hb.mono'
  · exact (((hm.comp measurable_fst).mul (hm.comp (roundRotation_measurable L))).mul
      (((hmF.comp measurable_fst).pow_const (2 : ℕ)).mul hmf)).aestronglyMeasurable
  · filter_upwards [] with a
    have h0 : 0 ≤ ρS a.1 * F a.1^2 := mul_nonneg (hρ0 _) (sq_nonneg _)
    have h1 : 0 ≤ ρS (L.roundRotation a.2 a.1) := hρ0 _
    have hΛ : 0 ≤ Λ := h1.trans (hρΛ _)
    have hh := mul_le_mul (hρΛ (r • (L.roundRotation a.2 a.1).val)) (hf a) (abs_nonneg _) hΛ
    calc
      _ = (ρS a.1 * F a.1^2) * (ρS (L.roundRotation a.2 a.1) * |f a|) := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (F a.1)),
          abs_of_nonneg (hρ0 (r • a.1.val)), abs_of_nonneg (hρ0 (r • (L.roundRotation a.2 a.1).val))]
        ring
      _ ≤ (ρS a.1 * F a.1^2) * (Λ * M) := mul_le_mul_of_nonneg_left hh h0
      _ = _ := mul_comm _ _

omit [MeasurableMul₂ Γ] in
theorem weighted_right_square_integrable (L : HalfTimeRotationLaw Γ H) {t : ℝ} (ht : 0 < t)
    (inv : Γ ≃ᵐ Γ) (hinv : MeasurePreserving inv (L.law t) (L.law t))
    (hInv : ∀ g, L.rotation (inv g) = (L.rotation g).symm)
    (ρ : H → ℝ) (r Λ : ℝ) (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρΛ : ∀ y, ρ y ≤ Λ)
    (F : S → ℝ) (hmF : Measurable F) (hMass : Integrable (fun x : S ↦ ρ (r • x.val) * F x^2) ω)
    (f : S × Γ → ℝ) (hmf : Measurable f) (M : ℝ) (hf : ∀ a, |f a| ≤ M)
    (hrev : ∀ x g, f (L.roundRotation g x, inv g) = f (x,g)) :
    Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
      (F (L.roundRotation a.2 a.1)^2 * f a)) ((ω).prod (L.law t)) := by
  have hi := weighted_left_square_integrable L ht ρ r Λ hρ hρ0 hρΛ F hmF hMass f hmf M hf
  have hr := (round_rotation_reversal_measurePreserving L t ht inv hinv).integrable_comp_of_integrable hi
  refine hr.congr (Eventually.of_forall fun a ↦ ?_)
  have hback : L.roundRotation (inv a.2) (L.roundRotation a.2 a.1) = a.1 := by
    apply Subtype.ext
    rw [roundRotation_val, roundRotation_val, hInv, LinearIsometryEquiv.symm_apply_apply]
  simp only [Function.comp_apply, hrev, hback, mul_comm (ρ (r • (L.roundRotation a.2 a.1).val))]

omit [MeasurableMul₂ Γ] [SecondCountableTopology H] [Nontrivial H] in
theorem pairMeasure_memLp_sqFactors
    (L : HalfTimeRotationLaw Γ H) (ρ : H → ℝ) (r t : ℝ)
    (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (F f : S × Γ → ℝ) (hmF : Measurable F) (hmf : Measurable f)
    (hf0 : ∀ a, 0 ≤ f a)
    (hI : Integrable (fun a : S × Γ ↦ (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) *
      (F a ^ 2 * f a)) ((ω).prod (L.law t))) :
    MemLp (fun a : S × Γ ↦ F a * Real.sqrt (f a)) 2 (pairMeasure L ρ r t) := by
  apply (memLp_two_iff_integrable_sq ((hmF.mul (Real.continuous_sqrt.measurable.comp hmf)).aestronglyMeasurable)).2
  rw [integrable_pairMeasure_iff L ρ r t hρ hρ0]
  refine hI.congr ?_
  filter_upwards [] with a
  change _ = (ρ (r • a.1.val) * ρ (r • (L.roundRotation a.2 a.1).val)) * (F a * Real.sqrt (f a)) ^ 2
  rw [mul_pow, Real.sq_sqrt (hf0 a)]

/-- The round-sphere comparison for all measurable nonnegative charges of finite
weighted (L²) mass. The joint integrability requirements follow from the
bounded density and the genuine measurable finite normal law. -/
theorem angular_comparison_round_L2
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
    (hpm : ∀ i, Measurable (p · i)) (hνm : ∀ i, Measurable (ν · i))
    (F G : S → ℝ) (hmF : Measurable F) (hmG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFR : Integrable (fun x : S ↦ ρ (r • x.val) * F x ^ 2) ω)
    (hGR : Integrable (fun x : S ↦ ρ (r • x.val) * G x ^ 2) ω) :
    (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * exteriorAngle L p ν hν a ∂pairMeasure L ρ r t) ≤
      2 * (∫ a, F a.1 * G (L.roundRotation a.2 a.1) * rotationAngle L p ν hν a ∂pairMeasure L ρ r t) +
      960*K*D*Real.sqrt t *
        Real.sqrt (∫ x : S, ρ (r • x.val) * F x ^ 2 ∂ω) *
        Real.sqrt (∫ x : S, ρ (r • x.val) * G x ^ 2 ∂ω) := by
  let μ := pairMeasure L ρ r t
  let err := move L p ν hν
  let f : S × Γ → ℝ := fun a ↦ F a.1
  let g : S × Γ → ℝ := fun a ↦ G (L.roundRotation a.2 a.1)
  have hme : Measurable err := move_measurable L inv hInv p ν hν hpm hνm
  have he0 (a) : 0 ≤ err a := (move_bounds L p ν hν hp hpMass a).1
  have heB (a) : |err a| ≤ 8 := by rw [abs_of_nonneg (he0 a)]; exact (move_bounds L p ν hν hp hpMass a).2
  have hrev (x : S) (g : Γ) : err (L.roundRotation g x, inv g) = err (x,g) :=
    move_reversal L p ν hν x g (inv g) (hInv g)
  have hFM' := weighted_left_square_integrable L ht ρ r Λ hρ hρ0 hρΛ F hmF hFR err hme 8 heB
  have hGM' := weighted_left_square_integrable L ht ρ r Λ hρ hρ0 hρΛ G hmG hGR err hme 8 heB
  have hGR' := weighted_right_square_integrable L ht inv hinv hInv ρ r Λ hρ hρ0 hρΛ
    G hmG hGR err hme 8 heB hrev
  have hmf : Measurable f := hmF.comp measurable_fst
  have hmg : Measurable g := hmG.comp (roundRotation_measurable L)
  have hFM := pairMeasure_memLp_sqFactors L ρ r t hρ hρ0 f err hmf hme he0 hFM'
  have hGM := pairMeasure_memLp_sqFactors L ρ r t hρ hρ0 g err hmg hme he0 hGR'
  have hFaux := weighted_left_square_integrable L ht ρ r Λ hρ hρ0 hρΛ F hmF hFR
    (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by norm_num)
  have hGaux := weighted_right_square_integrable L ht inv hinv hInv ρ r Λ hρ hρ0 hρΛ
    G hmG hGR (fun _ ↦ 1) measurable_const 1 (fun _ ↦ by norm_num) (fun _ _ ↦ rfl)
  have hf : MemLp f 2 μ := by
    simpa only [Real.sqrt_one, mul_one] using pairMeasure_memLp_sqFactors L ρ r t hρ hρ0
      f (fun _ ↦ 1) hmf measurable_const (fun _ ↦ zero_le_one) hFaux
  have hg : MemLp g 2 μ := by
    simpa only [Real.sqrt_one, mul_one] using pairMeasure_memLp_sqFactors L ρ r t hρ hρ0
      g (fun _ ↦ 1) hmg measurable_const (fun _ ↦ zero_le_one) hGaux
  have hfg := memLp_one_iff_integrable.mp (hf.mul hg)
  have hAngle (A : S × Γ → ℝ) (hmA : Measurable A) (hB : ∀ a, 0 ≤ A a ∧ A a ≤ 1) :
      Integrable (fun a ↦ f a * g a * A a) μ := by
    apply hfg.norm.mono' ((hmf.mul hmg).mul hmA).aestronglyMeasurable
    filter_upwards [] with a
    change |(f a * g a) * A a| ≤ |f a * g a|
    rw [abs_mul, abs_of_nonneg (hB a).1]
    exact (mul_le_mul_of_nonneg_left (hB a).2 (abs_nonneg (f a * g a))).trans_eq (mul_one _)
  have hExt := hAngle (exteriorAngle L p ν hν) (exteriorAngle_measurable L p ν hν hpm hνm)
    (exteriorAngle_bounds L p ν hν hp hpMass)
  have hRot := hAngle (rotationAngle L p ν hν) (rotationAngle_measurable L p ν hν hpm hνm)
    (rotationAngle_bounds L p ν hν hp hpMass)
  exact angular_comparison_round L inv ht hinv hInv ρ hρ Λ r K D T hρ0 hρΛ hK0 hD0 hK hD htT
    p ν hν hp hpMass F G hF0 hG0 hFR hGR hExt hRot hFM hGM hFM' hGM' hGR'

end YauGap.RoundNormal
