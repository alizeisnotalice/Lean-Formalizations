module

public import Gap.Recovery.AnnulusAngleIntegrated

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem phase_rotationPair_integral_marginals (hn : 0 < n)
    (ν : Measure (TensorRotationGroup n)) [IsProbabilityMeasure ν] {f : UnitRound n → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    let area := Rotation.sphericalProbability (Amb n)
    let L := roundRotationHeatLaw n hn
    (∫ p : UnitRound n × TensorRotationGroup n, f p.1 ∂area.prod ν) = (∫ x,f x ∂area) ∧
    (∫ p : UnitRound n × TensorRotationGroup n, f (L.roundRotation p.2 p.1) ∂area.prod ν) = (∫ x,f x ∂area) := by
  intro area L
  let _ : IsFiniteMeasure ν := ⟨by simp⟩
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let _ : SFinite ν := inferInstance
  have hi : Integrable (fun p : UnitRound n × TensorRotationGroup n => f p.1) (area.prod ν) :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable M (ae_of_all _ fun p => hM p.1)
  have hj : Integrable (fun p : UnitRound n × TensorRotationGroup n => f (L.roundRotation p.2 p.1)) (area.prod ν) :=
    Integrable.of_bound (hf.comp (roundRotation_measurable L)).aestronglyMeasurable M
      (ae_of_all _ fun p => hM (L.roundRotation p.2 p.1))
  refine ⟨?_,?_⟩
  · rw [integral_prod _ hi]
    simp
  · rw [integral_prod_symm _ hj]
    have h : ∀ g, (∫ x, f (L.roundRotation g x) ∂area) = ∫ x, f x ∂area := by
      intro g
      exact (measurePreserving_roundRotation L g).integral_comp' f
    simp_rw [h]
    simp

/-- At each fixed smooth stress the angular quadratic form is uniformly
continuous in the L¹ input among bounded charges. The bound works at
every heat time for the same actual rotation law. -/
theorem round_bivector_angular_boundedLone_lipschitz (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) {f g : Amb n → ℝ},
      Measurable f → Measurable g →
      (∀ x, ‖x‖ = Real.sqrt n → |f x| ≤ M) →
      (∀ x, ‖x‖ = Real.sqrt n → |g x| ≤ M) →
      |RoundNormal.angularIHat n hn ρ A t (f ∘ radial n) (f ∘ radial n) -
        RoundNormal.angularIHat n hn ρ A t (g ∘ radial n) (g ∘ radial n)| ≤
        C*(∫ x, |f x-g x| ∂round n) := by
  let L := roundRotationHeatLaw n hn
  let area := Rotation.sphericalProbability (Amb n)
  let a := RoundNormal.rotationBivectorAngle n hn A
  let r := ρ ∘ radial n
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((h.1.continuous.comp (continuous_radial n)).continuousOn (s := (univ : Set (UnitRound n))))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (rotationBivectorAngle_continuous hn h).continuousOn
  let E := (max 0 R)^2*max 0 K
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2*(E*M),by positivity,?_⟩
  intro t f g hf hg hfb hgb
  let μ := tensorHeatLaw n hn (Real.toNNReal t)
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure μ := ⟨by simp⟩
  let X := UnitRound n × TensorRotationGroup n
  let x := fun p : X => radial n p.1
  let y := fun p : X => radial n (L.roundRotation p.2 p.1)
  let W := fun p : X => (r p.1*r (L.roundRotation p.2 p.1))*a p
  let J := fun F : Amb n → ℝ => fun p : X => W p*(F (x p)*F (y p))
  have hx : Measurable x := (continuous_radial n).measurable.comp measurable_fst
  have hy : Measurable y := (continuous_radial n).measurable.comp (roundRotation_measurable L)
  have hW : Measurable W := ((h.1.continuous.measurable.comp hx).mul
    (h.1.continuous.measurable.comp hy)).mul (rotationBivectorAngle_continuous hn h).measurable
  have hWb (p : X) : |W p| ≤ E := by
    have hr (u : UnitRound n) : |r u| ≤ max 0 R :=
      (hR u (mem_univ _)).trans (le_max_right _ _)
    have ha (q : X) : |a q| ≤ max 0 K := (hK q (mem_univ _)).trans (le_max_right _ _)
    dsimp only [W,E]
    rw [abs_mul,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hr _) (hr _) (abs_nonneg _) (le_max_left _ _)) (ha _)
      (abs_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
  have hInt {F : Amb n → ℝ} (hF : Measurable F)
      (hb : ∀ v, ‖v‖ = Real.sqrt n → |F v| ≤ M) : Integrable (J F) (area.prod μ) := by
    have hB (p : X) : |J F p| ≤ E*(M*M) := by
      dsimp only [J]
      rw [abs_mul]
      simp only [abs_mul (F (x p)) (F (y p))]
      exact mul_le_mul (hWb p) (mul_le_mul (hb _ (norm_radial _)) (hb _ (norm_radial _)) (abs_nonneg _) hM)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hE
    exact Integrable.of_bound (hW.mul ((hF.comp hx).mul (hF.comp hy))).aestronglyMeasurable _
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hB p)
  have hPair (F : Amb n → ℝ) :
      RoundNormal.angularIHat n hn ρ A t (F ∘ radial n) (F ∘ radial n) =
        ∫ p,J F p ∂area.prod μ := by
    unfold RoundNormal.angularIHat RoundNormal.pairMeasure
    change (∫ p, F (x p)*F (y p)*a p ∂weightedRotationMeasure area μ (fun g x => L.roundRotation g x) r) = _
    rw [integral_weightedRotationMeasure area μ _ r
      (h.1.continuous.comp (continuous_radial n)).measurable (roundRotation_measurable L)
      (fun x => (h.2.2.2 (radial n x) (norm_radial x)).1.le)]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp [J,W]; ring
  rw [hPair f,hPair g,← integral_sub (hInt hf hfb) (hInt hg hgb)]
  let d := fun v : UnitRound n => |f (radial n v)-g (radial n v)|
  have hd : Measurable d := (continuous_abs.measurable.comp (hf.sub hg)).comp (continuous_radial n).measurable
  have hdb (v : UnitRound n) : ‖d v‖ ≤ M+M := by
    dsimp [d]
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hfb _ (norm_radial _)) (hgb _ (norm_radial _)))
  have hMarg := phase_rotationPair_integral_marginals hn μ hd hdb
  have hI₁ : Integrable (fun p : X => d p.1) (area.prod μ) :=
    Integrable.of_bound (hd.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun p => hdb p.1)
  have hI₂ : Integrable (fun p : X => d (L.roundRotation p.2 p.1)) (area.prod μ) :=
    Integrable.of_bound (hd.comp (roundRotation_measurable L)).aestronglyMeasurable _
      (ae_of_all _ fun p => hdb (L.roundRotation p.2 p.1))
  have hpt (p : X) : |J f p-J g p| ≤ (E*M)*(d p.1+d (L.roundRotation p.2 p.1)) := by
    have he : J f p-J g p = W p*((f (x p)-g (x p))*f (y p) + g (x p)*(f (y p)-g (y p))) := by
      dsimp only [J]
      ring
    rw [he,abs_mul]
    have hF := abs_add_le ((f (x p)-g (x p))*f (y p)) (g (x p)*(f (y p)-g (y p)))
    rw [abs_mul,abs_mul] at hF
    have hF' := hF.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hfb _ (norm_radial _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hgb _ (norm_radial _)) (abs_nonneg _)))
    have he' := mul_le_mul (hWb p) hF' (abs_nonneg _) hE
    dsimp only [d,x,y] at *
    exact he'.trans_eq (by ring)
  refine (abs_integral_le_integral_abs.trans (integral_mono
    ((hInt hf hfb).sub (hInt hg hgb)).abs ((hI₁.add hI₂).const_mul _) hpt)).trans_eq ?_
  rw [integral_const_mul]
  have hSum := integral_add hI₁ hI₂
  rw [hMarg.1,hMarg.2] at hSum
  change E*M*(∫ p : X,d p.1+d (L.roundRotation p.2 p.1) ∂area.prod μ) = _
  rw [hSum]
  have hMass : (∫ x,d x ∂area) = ∫ v, |f v-g v| ∂round n := by
    unfold round
    exact (integral_map (continuous_radial n).measurable.aemeasurable
      (continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable).symm
  rw [hMass]
  ring

end YauGap.Recovery
