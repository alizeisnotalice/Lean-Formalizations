module

public import Gap.Recovery.Occupation
public import Gap.Recovery.RotationTimeKernel

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory
open scoped ENNReal

universe u

/-- A finite list of independent increments, represented by nested
products so the next increment can be integrated first. -/
def FiniteIncrements (G : Type u) : ℕ → Type u
  | 0 => PUnit
  | m+1 => G × FiniteIncrements G m

instance instMeasurableSpaceFiniteIncrements {G : Type*} [MeasurableSpace G] :
    (m : ℕ) → MeasurableSpace (FiniteIncrements G m)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | m+1 => @Prod.instMeasurableSpace _ _ ‹MeasurableSpace G› (instMeasurableSpaceFiniteIncrements m)

/-- Independent increments with the same one-step law. -/
def finiteIncrementLaw {G : Type*} [MeasurableSpace G] (μ : Measure G) :
    (m : ℕ) → Measure (FiniteIncrements G m)
  | 0 => Measure.dirac PUnit.unit
  | m+1 => μ.prod (finiteIncrementLaw μ m)

instance instIsProbabilityMeasureFiniteIncrementLaw {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    (m : ℕ) → IsProbabilityMeasure (finiteIncrementLaw μ m)
  | 0 => Measure.dirac.isProbabilityMeasure
  | m+1 => by
    let _ := instIsProbabilityMeasureFiniteIncrementLaw μ m
    change IsProbabilityMeasure (μ.prod (finiteIncrementLaw μ m))
    infer_instance

variable {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]

/-- The left-endpoint occupation sum on the actual finite trajectory
obtained by successively applying the increments to the state. -/
def finiteOccupation (T : G → X → X) (F : X → ℝ≥0∞) (δ : ℝ≥0∞) :
    (m : ℕ) → FiniteIncrements G m → X → ℝ≥0∞
  | 0, _, _ => 0
  | m+1, p, x => δ*F x + finiteOccupation T F δ m p.2 (T p.1 x)

theorem finiteOccupation_measurable {T : G → X → X} {F : X → ℝ≥0∞}
    (hT : Measurable (Function.uncurry T)) (hF : Measurable F) (δ : ℝ≥0∞) :
    ∀ m, Measurable (Function.uncurry (finiteOccupation T F δ m)) := by
  intro m
  induction m with
  | zero => exact measurable_const
  | succ m hm =>
    let f : (G × FiniteIncrements G m) × X → FiniteIncrements G m × X :=
      fun p => (p.1.2,T p.1.1 p.2)
    have hf : Measurable f := measurable_fst.snd.prodMk (hT.comp (measurable_fst.fst.prodMk measurable_snd))
    exact ((hF.comp measurable_snd).const_mul δ).add (hm.comp hf)

/-- Conditioning the occupation sum on the first increment gives the
finite Markov recursion. -/
theorem finiteOccupation_mean_step (μ : Measure G) [IsProbabilityMeasure μ]
    {T : G → X → X} {F : X → ℝ≥0∞} (hT : Measurable (Function.uncurry T)) (hF : Measurable F)
    (δ : ℝ≥0∞) (m : ℕ) (x : X) :
    (∫⁻ p, finiteOccupation T F δ (m+1) p x ∂finiteIncrementLaw μ (m+1)) =
      δ*F x + ∫⁻ g, ∫⁻ p, finiteOccupation T F δ m p (T g x) ∂finiteIncrementLaw μ m ∂μ := by
  have ht : Measurable (fun p : G × FiniteIncrements G m => finiteOccupation T F δ m p.2 (T p.1 x)) :=
    (finiteOccupation_measurable hT hF δ m).comp
      (measurable_snd.prodMk (hT.comp (measurable_fst.prodMk measurable_const)))
  change (∫⁻ p, δ*F x+finiteOccupation T F δ m p.2 (T p.1 x) ∂μ.prod (finiteIncrementLaw μ m)) = _
  have hsum : Measurable (fun p : G × FiniteIncrements G m =>
      δ*F x+finiteOccupation T F δ m p.2 (T p.1 x)) :=
    (measurable_const (a := δ*F x)).add ht
  rw [lintegral_prod _ hsum.aemeasurable]
  calc
    _ = ∫⁻ g, δ*F x + ∫⁻ p, finiteOccupation T F δ m p (T g x) ∂finiteIncrementLaw μ m ∂μ := by
      apply lintegral_congr
      intro g
      change (∫⁻ p, (δ*F x)+finiteOccupation T F δ m p (T g x) ∂finiteIncrementLaw μ m) = _
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    _ = _ := by rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

/-- A uniform first-moment bound for every remaining length controls the
second moment of the actual independent-increment occupation sum. No
conditional law of a continuous process is assumed. -/
theorem finiteOccupation_squared_bound (μ : Measure G) [IsProbabilityMeasure μ]
    {T : G → X → X} {F : X → ℝ≥0∞} (hT : Measurable (Function.uncurry T)) (hF : Measurable F)
    (δ B : ℝ≥0∞) (N : ℕ)
    (hMean : ∀ m ≤ N, ∀ x, (∫⁻ p, finiteOccupation T F δ m p x ∂finiteIncrementLaw μ m) ≤ B) :
    ∀ m ≤ N, ∀ x, (∫⁻ p, (finiteOccupation T F δ m p x)^2 ∂finiteIncrementLaw μ m) ≤
      2*B*(∫⁻ p, finiteOccupation T F δ m p x ∂finiteIncrementLaw μ m) := by
  intro m
  induction m with
  | zero => intro _ x; simp [finiteOccupation]
  | succ m ih =>
    intro hm x
    let ν := finiteIncrementLaw μ m
    let A := δ*F x
    let C := fun p : G × FiniteIncrements G m => finiteOccupation T F δ m p.2 (T p.1 x)
    have hC : Measurable C := (finiteOccupation_measurable hT hF δ m).comp
      (measurable_snd.prodMk (hT.comp (measurable_fst.prodMk measurable_const)))
    let E := ∫⁻ p, C p ∂μ.prod ν
    have hMean' : A+E ≤ B := by
      have he := finiteOccupation_mean_step μ hT hF δ m x
      rw [← lintegral_prod _ hC.aemeasurable] at he
      exact he.symm.le.trans (hMean (m+1) hm x)
    have h2 : (∫⁻ p, C p^2 ∂μ.prod ν) ≤ 2*B*E := by
      rw [lintegral_prod _ (hC.pow_const 2).aemeasurable]
      refine (lintegral_mono (fun g => ih (Nat.le_of_succ_le hm) (T g x))).trans_eq ?_
      rw [lintegral_const_mul _ hC.lintegral_prod_right',← lintegral_prod _ hC.aemeasurable]
    change (∫⁻ p, (A+C p)^2 ∂μ.prod ν) ≤ 2*B*(∫⁻ p, A+C p ∂μ.prod ν)
    have hEq : (∫⁻ p, (A+C p)^2 ∂μ.prod ν) = A^2+(2*A)*E+(∫⁻ p, C p^2 ∂μ.prod ν) := by
      simp_rw [add_sq]
      have hA : Measurable (fun p : G × FiniteIncrements G m => A^2+2*A*C p) :=
        (measurable_const (a := A^2)).add (hC.const_mul (2*A))
      rw [lintegral_add_left hA,
        lintegral_add_left measurable_const,lintegral_const_mul _ hC,lintegral_const,measure_univ,mul_one]
    rw [hEq,lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    have h₁ : A^2+(2*A)*E ≤ 2*B*A := by
      calc
        _ ≤ (2*A)*A+(2*A)*E := by
          apply add_le_add_left
          calc
            A^2 = A*A := pow_two _
            _ ≤ (A+A)*A := mul_le_mul_left (le_add_of_nonneg_right zero_le) _
            _ = (2*A)*A := by rw [two_mul]
        _ = (2*A)*(A+E) := by rw [mul_add]
        _ ≤ (2*A)*B := by gcongr
        _ = 2*B*A := by ac_rfl
    exact (add_le_add h₁ h2).trans_eq (by rw [mul_add])

end YauGap.Recovery
