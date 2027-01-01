module

public import Gap.Angular.AveragedAngles
public import Gap.Angular.MeasurableNormalLaw

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Rotation on the normalized sphere as a measurable equivalence. -/
noncomputable def sphereRotationEquiv [MeasurableSpace H] [BorelSpace H] (g : H ≃ₗᵢ[ℝ] H) :
    sphere (0 : H) 1 ≃ᵐ sphere (0 : H) 1 where
  toFun := Rotation.sphereIsometryMap g
  invFun := Rotation.sphereIsometryMap g.symm
  left_inv x := by
    apply Subtype.ext
    exact g.symm_apply_apply x.val
  right_inv x := by
    apply Subtype.ext
    exact g.apply_symm_apply x.val
  measurable_toFun := (Rotation.continuous_sphereIsometryMap g).measurable
  measurable_invFun := (Rotation.continuous_sphereIsometryMap g.symm).measurable

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ]
variable [MeasurableSpace H] [BorelSpace H]

noncomputable def HalfTimeRotationLaw.roundRotation (L : HalfTimeRotationLaw Γ H) (g : Γ) :
    sphere (0 : H) 1 ≃ᵐ sphere (0 : H) 1 :=
  sphereRotationEquiv (L.rotation g)

theorem roundRotation_val (L : HalfTimeRotationLaw Γ H) (g : Γ) (x : sphere (0 : H) 1) :
    (L.roundRotation g x).val = L.rotation g x.val := rfl

theorem roundRotation_measurable (L : HalfTimeRotationLaw Γ H) :
    Measurable (fun p : sphere (0 : H) 1 × Γ ↦ L.roundRotation p.2 p.1) := by
  exact (L.measurableAction.comp (measurable_snd.prodMk (measurable_subtypeVal.comp measurable_fst))).subtype_mk

namespace RoundNormal

variable {ι : Type*}
local notation "Sphere" => sphere (0 : H) 1

/-- One pair of normal labels on the actual rotated normalized sphere. -/
noncomputable def angleSample
    (L : HalfTimeRotationLaw Γ H) (ν : Sphere → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (x : Sphere) (g : Γ) (i j : ι) : AngleSample H where
  g := L.rotation g
  x := x.val
  u := ν x i
  v := ν (L.roundRotation g x) j
  x_unit := by simpa only [mem_sphere_iff_norm, sub_zero] using x.property
  u_unit := (hν x i).1
  v_unit := (hν (L.roundRotation g x) j).1
  u_tangent := (hν x i).2
  v_tangent := (hν (L.roundRotation g x) j).2

theorem angleSample_reverse
    (L : HalfTimeRotationLaw Γ H) (ν : Sphere → ι → H)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (x : Sphere) (g h : Γ) (hInv : L.rotation h = (L.rotation g).symm) (i j : ι) :
    angleSample L ν hν (L.roundRotation g x) h j i = (angleSample L ν hν x g i j).reverse := by
  have hh : L.roundRotation h (L.roundRotation g x) = x := by
    apply Subtype.ext
    rw [roundRotation_val, roundRotation_val, hInv, LinearIsometryEquiv.symm_apply_apply]
  simp only [angleSample, AngleSample.reverse]
  congr 2

variable [Fintype ι]

noncomputable def move (L : HalfTimeRotationLaw Γ H) (p : Sphere → ι → ℝ)
    (ν : Sphere → ι → H) (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0) (a : Sphere × Γ) : ℝ :=
  independentAverage (p a.1) (p (L.roundRotation a.2 a.1))
    (fun i j ↦ (angleSample L ν hν a.1 a.2 i j).movement)

noncomputable def rotationAngle (L : HalfTimeRotationLaw Γ H) (p : Sphere → ι → ℝ)
    (ν : Sphere → ι → H) (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0) (a : Sphere × Γ) : ℝ :=
  independentAverage (p a.1) (p (L.roundRotation a.2 a.1))
    (fun i j ↦ (angleSample L ν hν a.1 a.2 i j).rotationalAngle)

noncomputable def exteriorAngle (L : HalfTimeRotationLaw Γ H) (p : Sphere → ι → ℝ)
    (ν : Sphere → ι → H) (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0) (a : Sphere × Γ) : ℝ :=
  independentAverage (p a.1) (p (L.roundRotation a.2 a.1))
    (fun i j ↦ (angleSample L ν hν a.1 a.2 i j).bivectorAngle)

theorem move_reversal (L : HalfTimeRotationLaw Γ H) (p : Sphere → ι → ℝ)
    (ν : Sphere → ι → H) (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (x : Sphere) (g h : Γ) (hInv : L.rotation h = (L.rotation g).symm) :
    move L p ν hν (L.roundRotation g x, h) = move L p ν hν (x,g) := by
  have hh : L.roundRotation h (L.roundRotation g x) = x := by
    apply Subtype.ext
    rw [roundRotation_val, roundRotation_val, hInv, LinearIsometryEquiv.symm_apply_apply]
  simp only [move]
  change independentAverage (p (L.roundRotation g x)) (p (L.roundRotation h (L.roundRotation g x)))
    (fun i j ↦ (angleSample L ν hν (L.roundRotation g x) h i j).movement) = _
  simp only [hh, angleSample_reverse L ν hν x g h hInv]
  exact independentAverage_movement_reverse _ _ _

theorem move_le_left (L : HalfTimeRotationLaw Γ H) (p : Sphere → ι → ℝ)
    (ν : Sphere → ι → H) (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0)
    (hp : ∀ x i, 0 ≤ p x i) (hpMass : ∀ x, (∑ i, p x i) = 1)
    (x : Sphere) (g : Γ) :
    move L p ν hν (x,g) ≤
      ∑ i, p x i * (‖x.val - L.rotation g x.val‖^2 + ‖ν x i - L.rotation g (ν x i)‖^2) := by
  exact independentAverage_movement_le_left _ _ _ _ (hp x) (hp (L.roundRotation g x))
    (hpMass (L.roundRotation g x)) (fun _ _ ↦ rfl)

end RoundNormal

section RoundMeasure

variable [FiniteDimensional ℝ H]

theorem measurePreserving_roundRotation (L : HalfTimeRotationLaw Γ H) (g : Γ) :
    MeasurePreserving (L.roundRotation g) (Rotation.sphericalProbability H)
      (Rotation.sphericalProbability H) :=
  Rotation.measurePreserving_sphereIsometryMap_probability (L.rotation g)

end RoundMeasure

variable {n : ℕ}

/-- The actual trace-one normal law of a smoothed stress, represented on the
unit sphere via the radius normalization used in the bivector map. -/
theorem smoothPair_normal_sampling_unitSphere {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) :
    ∃ (p : sphere (0 : Amb n) 1 → Fin (n+2) → ℝ)
      (ν : sphere (0 : Amb n) 1 → Fin (n+2) → Amb n),
      (∀ i, Measurable (p · i) ∧ Measurable (ν · i)) ∧
        (∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫ = 0) ∧
        (∀ x i, 0 ≤ p x i) ∧ (∀ x, (∑ i, p x i) = 1) ∧
        (∀ x, (∑ i, p x i • InnerProductSpace.rankOne ℝ (ν x i) (ν x i)) =
          complement A (radial n x)) := by
  obtain ⟨p, ν, hm, hν⟩ := smoothPair_normal_sampling hn h
  let e : sphere (0 : Amb n) 1 → {x : Amb n // ‖x‖ = Real.sqrt n} :=
    fun x ↦ ⟨radial n x, norm_radial x⟩
  have he : Measurable e := (continuous_radial n).measurable.subtype_mk
  refine ⟨fun x ↦ p (e x), fun x ↦ ν (e x), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hm i).1.comp he, (hm i).2.comp he⟩
  · intro x i
    have hv := (hν (e x)).2.2.1 i
    refine ⟨hv.1, ?_⟩
    have ht : ⟪Real.sqrt n • x.val, ν (e x) i⟫ = 0 := hv.2
    rw [real_inner_smul_left] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)
  · exact fun x ↦ (hν (e x)).1
  · exact fun x ↦ (hν (e x)).2.1
  · exact fun x ↦ (hν (e x)).2.2.2

end YauGap
