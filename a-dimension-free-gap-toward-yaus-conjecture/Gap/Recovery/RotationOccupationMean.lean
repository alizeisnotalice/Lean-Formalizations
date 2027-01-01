module

public import Gap.Recovery.OccupationCheckpoints
public import Gap.Angular.ZonalHeatMatching

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry
open scoped ENNReal

variable {n : ℕ}

/-- Compact-group heat acting on a nonnegative measurable probe. -/
def rotationHeatProbe (hn : 0 < n) (t : ℝ) (F : TensorRotationGroup n → ℝ≥0∞)
    (q : TensorRotationGroup n) : ℝ≥0∞ :=
  ∫⁻ g, F (q*g) ∂tensorHeatLaw n hn t.toNNReal

theorem rotationHeatProbe_measurable (hn : 0 < n) (t : ℝ)
    {F : TensorRotationGroup n → ℝ≥0∞} (hF : Measurable F) :
    Measurable (rotationHeatProbe hn t F) := by
  let _ : IsProbabilityMeasure (tensorHeatLaw n hn t.toNNReal) := tensorHeatLaw_probability hn t.toNNReal
  let _ : SigmaFinite (tensorHeatLaw n hn t.toNNReal) := IsFiniteMeasure.toSigmaFinite _
  exact (hF.comp measurable_mul).lintegral_prod_right'

theorem rotationHeatProbe_zero (hn : 0 < n)
    {F : TensorRotationGroup n → ℝ≥0∞} (hF : Measurable F) (q : TensorRotationGroup n) :
    rotationHeatProbe hn 0 F q = F q := by
  unfold rotationHeatProbe tensorHeatLaw
  have hm : Measurable (fun g => F (q*g)) := hF.comp (measurable_const.mul measurable_id)
  rw [Real.toNNReal_zero,rotationHeatProbability_zero,lintegral_dirac' _ hm,mul_one]

theorem rotationHeatProbe_add (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {F : TensorRotationGroup n → ℝ≥0∞} (hF : Measurable F) (q : TensorRotationGroup n) :
    rotationHeatProbe hn (s+t) F q = rotationHeatProbe hn s (rotationHeatProbe hn t F) q := by
  let μ := tensorHeatLaw n hn s.toNNReal
  let ν := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t.toNNReal
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hK : tensorHeatLaw n hn (s+t).toNNReal =
      (μ.prod ν).map (fun p => p.1*p.2) := by
    have ht' : (s+t).toNNReal = s.toNNReal+t.toNNReal := Real.toNNReal_add hs ht
    unfold tensorHeatLaw μ ν
    rw [ht',rotationHeatProbability_convolution]
    rfl
  have hC : Measurable (fun g : TensorRotationGroup n => F (q*g)) :=
    hF.comp (measurable_const.mul measurable_id)
  unfold rotationHeatProbe
  have hm : Measurable (fun p : TensorRotationGroup n × TensorRotationGroup n => F (q*(p.1*p.2))) :=
    hC.comp measurable_mul
  rw [hK,lintegral_map hC measurable_mul,lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro g
  apply lintegral_congr
  intro k
  rw [mul_assoc]

/-- The observable may depend on the entire rotation, so this marginal
identity applies also to its tangent-plane motion and its angular loss. -/
theorem rotation_finiteOccupation_mean (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {F : TensorRotationGroup n → ℝ≥0∞} (hF : Measurable F) :
    ∀ m (q : TensorRotationGroup n),
      (∫⁻ p, finiteOccupation (fun (g q : TensorRotationGroup n) => q*g) F (ENNReal.ofReal δ) m p q
        ∂finiteIncrementLaw (tensorHeatLaw n hn δ.toNNReal) m) =
      ∑ j ∈ Finset.range m, ENNReal.ofReal δ * rotationHeatProbe hn ((j:ℝ)*δ) F q := by
  let μ := tensorHeatLaw n hn δ.toNNReal
  let T := fun (g q : TensorRotationGroup n) => q*g
  have hT : Measurable (Function.uncurry T) := measurable_snd.mul measurable_fst
  intro m
  induction m with
  | zero => intro q; simp [finiteOccupation]
  | succ m ih =>
    intro q
    change (∫⁻ p, finiteOccupation T F (ENNReal.ofReal δ) (m+1) p q
      ∂finiteIncrementLaw μ (m+1)) = _
    rw [finiteOccupation_mean_step μ hT hF]
    have he := lintegral_congr (μ := μ) (fun g => ih (T g q))
    rw [he,lintegral_finsetSum', Finset.sum_range_succ',add_comm]
    · apply congrArg₂ (·+·)
      · apply Finset.sum_congr rfl
        intro j _
        have hM : Measurable (fun g => rotationHeatProbe hn ((j:ℝ)*δ) F (T g q)) :=
          (rotationHeatProbe_measurable hn ((j:ℝ)*δ) hF).comp
          (show Measurable (fun g : TensorRotationGroup n => q*g) from measurable_const.mul measurable_id)
        rw [lintegral_const_mul _ hM]
        change _ * rotationHeatProbe hn δ (rotationHeatProbe hn ((j:ℝ)*δ) F) q = _
        rw [← rotationHeatProbe_add hn hδ.le (mul_nonneg (by positivity) hδ.le) hF]
        congr 2
        push_cast
        ring
      · simp [rotationHeatProbe_zero hn hF]
    · intro j _
      exact (((rotationHeatProbe_measurable hn ((j:ℝ)*δ) hF).comp
        (measurable_const.mul measurable_id)).const_mul _).aemeasurable

theorem actual_dyadic_rotation_occupation_mean (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {F : TensorRotationGroup n → ℝ≥0∞} (hF : Measurable F) (m : ℕ) (q : TensorRotationGroup n) :
    let δ := dyadicStepSize m l
    (∫⁻ p, finiteOccupation (fun (g q : TensorRotationGroup n) => q*g) F (ENNReal.ofReal δ)
        (dyadicStepCount m) (dyadicFlatten m p) q ∂dyadicRotationLaw (roundRotationHeatLaw n hn).law m l) =
      ∑ j ∈ Finset.range (dyadicStepCount m), ENNReal.ofReal δ * rotationHeatProbe hn ((j:ℝ)*δ) F q := by
  let δ := dyadicStepSize m l
  let μ := tensorHeatLaw n hn δ.toNNReal
  let T := fun (g q : TensorRotationGroup n) => q*g
  let g := fun p => finiteOccupation T F (ENNReal.ofReal δ) (dyadicStepCount m) p q
  have hT : Measurable (Function.uncurry T) := measurable_snd.mul measurable_fst
  have hg : Measurable g := (finiteOccupation_measurable hT hF (ENNReal.ofReal δ) (dyadicStepCount m)).comp
    (measurable_id.prodMk measurable_const)
  dsimp only
  rw [dyadicRotationLaw_eq_equalLaw]
  change (∫⁻ p, g (dyadicFlatten m p) ∂dyadicEqualLaw μ m) = _
  rw [← lintegral_map hg (dyadicFlatten_measurable m),(dyadicFlatten_measurePreserving μ m).map_eq]
  exact rotation_finiteOccupation_mean hn (dyadicStepSize_pos m hl) hF (dyadicStepCount m) q

end YauGap.Recovery
