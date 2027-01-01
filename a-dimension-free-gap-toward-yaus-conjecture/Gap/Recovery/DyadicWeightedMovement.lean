module

public import Gap.Recovery.PhysicalOccupationMoment
public import Gap.Recovery.OccupationCheckpoints
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection
open scoped ENNReal ContDiff Interval

variable {n : ℕ}

/-- The integrand for the contribution of a sampled unit director to the
movement error. Its density is evaluated at the inverse rotation of the
source point, on the same dyadic sample. -/
def occupationMovement (f : Amb n → ℝ) (x : RoundSupport n) (a : Amb n)
    (g : TensorRotationGroup n) : ℝ :=
  f (roundPullback g x).1 * ‖(g : End n) a - a‖ ^ 2

/-- On a sufficiently fine physical dyadic path, the genuine occupation
and the genuine maximal displacement share a dimension-free bound on
their product. -/
theorem actual_dyadic_weighted_movement (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B) :
    ∃ γ > 0, ∀ m : ℕ, dyadicStepSize m l < γ → ∀ (x : RoundSupport n) (a : Amb n), ‖a‖ = 1 →
      (∫⁻ p, finiteOccupation (fun (g q : TensorRotationGroup n) => q*g)
        (fun g => ENNReal.ofReal (occupationMovement f x a g)) (ENNReal.ofReal (dyadicStepSize m l))
        (dyadicStepCount m) (dyadicFlatten m p) 1 ∂dyadicRotationLaw (roundRotationHeatLaw n hn).law m l) ≤
      (ENNReal.ofReal (16384*l^2)) ^ (1/2 : ℝ) * (2*(ENNReal.ofReal (B+ε))^2) ^ (1/2 : ℝ) := by
  obtain ⟨γ,hγ,hO⟩ := actual_dyadicOccupation_sq hn hl hf hf₀ hB hε hJ
  refine ⟨γ,hγ,?_⟩
  intro m hm x a ha
  let L := roundRotationHeatLaw n hn
  let μ := dyadicRotationLaw L.law m l
  let δ := ENNReal.ofReal (dyadicStepSize m l)
  let F := fun y : RoundSupport n => ENNReal.ofReal (f y.1)
  let W := fun g => ENNReal.ofReal (occupationMovement f x a g)
  let T := fun (g q : TensorRotationGroup n) => q*g
  let D := dyadicRotationDisplacement L a m
  let O := fun p => finiteOccupation roundPullback F δ (dyadicStepCount m) (dyadicFlatten m p) x
  have hD := dyadicRotationDisplacement_measurable L a m
  have hF : Measurable F := (hf.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal
  have hOm : Measurable O := (finiteOccupation_measurable (roundPullback_measurable n)
    hF δ (dyadicStepCount m)).comp ((dyadicFlatten_measurable m).prodMk measurable_const)
  have hC (p : DyadicRotationSegment (TensorRotationGroup n) m) :
      finiteOccupation T W δ (dyadicStepCount m) (dyadicFlatten m p) 1 ≤
        (ENNReal.ofReal (D p))^2 * O p := by
    let U := fun g : TensorRotationGroup n => roundPullback g x
    have hU : ∀ g q, U (T g q) = roundPullback g (U q) :=
      fun g q => roundPullback_mul q g x
    have hUx : U 1 = x := by apply Subtype.ext; simp [U,roundPullback]
    have h := dyadicFlatten_occupation_mono W (fun g => (ENNReal.ofReal (D p))^2 * F (U g))
      δ m p 1 (by
        intro g hg
        simp only [one_mul]
        have hNorm := dyadicRotationDisplacement_checkpoint L a m p hg
        have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        have h0 := hf₀ (U g).1 (U g).property
        unfold W occupationMovement
        rw [ENNReal.ofReal_mul h0, ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
        have he : ENNReal.ofReal ‖(g : End n) a - a‖ ^ 2 ≤ ENNReal.ofReal (D p) ^ 2 := by
          rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow
            (dyadicRotationDisplacement_nonneg L a m p)]
          exact ENNReal.ofReal_le_ofReal hSq
        exact mul_le_mul_left he _)
    rw [finiteOccupation_factor, show (fun g => F (U g)) = F ∘ U from rfl,
      finiteOccupation_pullback T roundPullback F δ U hU, hUx] at h
    exact h
  have hDM : (∫⁻ p, (ENNReal.ofReal (D p))^4 ∂μ) ≤ ENNReal.ofReal (16384*l^2) := by
    let _ : IsProbabilityMeasure μ := dyadicRotationLaw_probability L m hl
    have hI := dyadicRotationDisplacement_fourth_integrable L ha m μ
    have he : (∫⁻ p, (ENNReal.ofReal (D p))^4 ∂μ) =
        ∫⁻ p, ENNReal.ofReal (D p^4) ∂μ := by
      apply lintegral_congr
      intro p
      exact (ENNReal.ofReal_pow (dyadicRotationDisplacement_nonneg L a m p) 4).symm
    rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => pow_nonneg
      (dyadicRotationDisplacement_nonneg L a m _) _)]
    exact ENNReal.ofReal_le_ofReal (actual_dyadic_rotation_fourth_le hn ha m hl)
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := (2:ℝ)) (q := (2:ℝ))
    (by constructor <;> norm_num) ((hD.ennreal_ofReal.pow_const (2:ℕ)).aemeasurable)
    hOm.aemeasurable
  have hPow (z : ℝ≥0∞) : z ^ (2:ℝ) = z ^ (2:ℕ) := ENNReal.rpow_natCast z 2
  simp only [Pi.mul_apply,hPow] at hCS
  apply (lintegral_mono hC).trans
  apply hCS.trans
  have hFirst :
      (∫⁻ p, ((ENNReal.ofReal (D p))^2)^2 ∂μ) ≤ ENNReal.ofReal (16384*l^2) := by
    simpa [← pow_mul] using hDM
  exact mul_le_mul' (ENNReal.rpow_le_rpow hFirst (by norm_num))
    (ENNReal.rpow_le_rpow (hO m hm x) (by norm_num))

end YauGap.Recovery
