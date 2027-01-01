module

public import Gap.Recovery.AnnulusAngleRow

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection Transfer Metric InnerProductSpace
open scoped ENNReal ContDiff Interval InnerProductSpace TensorProduct

variable {n : ℕ}

theorem annulus_pair_disintegrate (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : Continuous V)
    {a : UnitRound n × TensorRotationGroup n → ℝ} (ha : Continuous a) (t : ℝ) :
    (∫ p, V (radial n p.1)*V (radial n ((roundRotationHeatLaw n hn).roundRotation p.2 p.1))*a p
      ∂RoundNormal.pairMeasure (roundRotationHeatLaw n hn) ρ (Real.sqrt n) t) =
    ∫ x, (ρ*V) (radial n x)*annulusRotationRow hn (ρ*V) a t x
        ∂Rotation.sphericalProbability (Amb n) := by
  let L := roundRotationHeatLaw n hn
  let area := Rotation.sphericalProbability (Amb n)
  let μ := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t.toNNReal
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite _
  let _ : IsFiniteMeasureOnCompacts (area.prod μ) :=
    ⟨fun s _ => (measure_mono (μ := area.prod μ) (subset_univ s)).trans_lt
      (by rw [measure_univ]; exact ENNReal.one_lt_top)⟩
  let ρ₀ := ρ ∘ radial n
  let R := fun p : UnitRound n × TensorRotationGroup n => L.roundRotation p.2 p.1
  let J := fun p : UnitRound n × TensorRotationGroup n =>
    (ρ*V) (radial n p.1) * ((ρ*V) ((p.2 : End n) (radial n p.1)) * a p)
  have hJ : Continuous J :=
    (((h.1.continuous.mul hV).comp ((continuous_radial n).comp continuous_fst)).mul
      (((h.1.continuous.mul hV).comp ((continuous_subtypeVal.comp continuous_snd).clm_apply
        ((continuous_radial n).comp continuous_fst))).mul ha))
  have hIJ : Integrable J (area.prod μ) :=
    hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold RoundNormal.pairMeasure
  change (∫ p, V (radial n p.1)*V (radial n (R p))*a p ∂
    weightedRotationMeasure area μ (fun g x => L.roundRotation g x) ρ₀) = _
  rw [integral_weightedRotationMeasure area μ _ ρ₀ (h.1.continuous.comp (continuous_radial n)).measurable
    (roundRotation_measurable L) (fun x => (h.2.2.2 (radial n x) (norm_radial x)).1.le)]
  have he : (∫ p, (ρ₀ p.1*ρ₀ (R p))*(V (radial n p.1)*V (radial n (R p))*a p) ∂area.prod μ) =
      ∫ p,J p ∂area.prod μ := by
    apply integral_congr_ae
    apply ae_of_all
    rintro ⟨x,g⟩
    have hx : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
      let G := Unitary.linearIsometryEquiv g
      change G (Real.sqrt n • x.1) = Real.sqrt n • G x.1
      exact map_smul G _ _
    dsimp [J,ρ₀,R]
    rw [hx]
    ring
  rw [he,integral_prod _ hIJ]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ g, (ρ*V) (radial n x)*((ρ*V) ((g : End n) (radial n x))*a (x,g)) ∂μ) = _
  rw [integral_const_mul]
  rfl

theorem annulus_pair_time_swap (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f)
    {a : UnitRound n × TensorRotationGroup n → ℝ} (ha : Continuous a) {l : ℝ} (hl : 0 < l) :
    (∫ t in l/2..l, ∫ x, f (radial n x)*annulusRotationRow hn f a t x
        ∂Rotation.sphericalProbability (Amb n)) =
    ∫ x, f (radial n x)*(∫ t in l/2..l, annulusRotationRow hn f a t x)
        ∂Rotation.sphericalProbability (Amb n) ∧
    Integrable (fun x => f (radial n x)*(∫ t in l/2..l, annulusRotationRow hn f a t x))
        (Rotation.sphericalProbability (Amb n)) := by
  let area := Rotation.sphericalProbability (Amb n)
  let time := volume.restrict (Ioc (l/2) l)
  let J := fun p : ℝ × UnitRound n => f (radial n p.2)*annulusRotationRow hn f a p.1 p.2
  have hJ : Continuous J := ((hf.comp (continuous_radial n)).comp continuous_snd).mul
    (annulusRotationRow_joint_continuous hn hf ha)
  let _ : IsFiniteMeasure time := Real.isFiniteMeasure_restrict_Ioc _ _
  have htime : Smoothing.CompactParam time (fun t => t) :=
    ⟨aestronglyMeasurable_id,Icc (l/2) l,isCompact_Icc,
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht⟩
  have harea : Smoothing.CompactParam area (fun x => x) :=
    ⟨aestronglyMeasurable_id,univ,isCompact_univ,ae_of_all _ fun _ => mem_univ _⟩
  have hi : Integrable J (time.prod area) := (htime.prod harea).integrable hJ
  rw [intervalIntegral.integral_of_le (show l/2 ≤ l by linarith)]
  simp_rw [intervalIntegral.integral_of_le (show l/2 ≤ l by linarith),← integral_const_mul]
  exact ⟨integral_integral_swap hi,hi.integral_prod_right⟩

/-- The integrated exterior angle is bounded by the actual tangent
angle and the true positive mass, from one heat-primitive budget. -/
theorem actual_annulus_angle_integrated (hn : 0 < n) {ρ V : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hV : ContDiff ℝ ∞ V)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x) {l : ℝ} (hl : 0 < l) {B : ℝ} (hB : 0 ≤ B)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l (ρ*V) x.1 ≤ B) :
    (∫ t in l/2..l, RoundNormal.angularIHat n hn ρ A t (V ∘ radial n) (V ∘ radial n)) ≤
      2*(∫ t in l/2..l, RoundNormal.angularI n hn ρ A t (V ∘ radial n) (V ∘ radial n)) +
        4096*l*B*(∫ x,V x ∂weighted ρ) := by
  let f := ρ*V
  let a := RoundNormal.rotationBivectorAngle n hn A
  let b := RoundNormal.rotationTangentAngle n hn A
  let area := Rotation.sphericalProbability (Amb n)
  let L := roundRotationHeatLaw n hn
  have hf : ContDiff ℝ ∞ f := h.1.mul hV
  have hF (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ f x :=
    mul_nonneg (h.2.2.2 x hx).1.le (hV₀ x hx)
  have ha : Continuous a := rotationBivectorAngle_continuous hn h
  have hb : Continuous b := rotationTangentAngle_continuous hn h
  unfold RoundNormal.angularIHat RoundNormal.angularI
  change (∫ t in l/2..l, ∫ p, V (radial n p.1)*V (radial n (L.roundRotation p.2 p.1))*a p
    ∂RoundNormal.pairMeasure L ρ (Real.sqrt n) t) ≤
    2*(∫ t in l/2..l, ∫ p, V (radial n p.1)*V (radial n (L.roundRotation p.2 p.1))*b p
      ∂RoundNormal.pairMeasure L ρ (Real.sqrt n) t)+_
  have he (c : UnitRound n × TensorRotationGroup n → ℝ) (hc : Continuous c) :
      (∫ t in l/2..l, ∫ p, V (radial n p.1)*V (radial n (L.roundRotation p.2 p.1))*c p
        ∂RoundNormal.pairMeasure L ρ (Real.sqrt n) t) =
        ∫ t in l/2..l, ∫ x, f (radial n x)*annulusRotationRow hn f c t x ∂area := by
    apply intervalIntegral.integral_congr
    intro t _
    exact annulus_pair_disintegrate hn h hV.continuous hc t
  rw [he a ha,he b hb]
  obtain ⟨hA,hiA⟩ := annulus_pair_time_swap hn hf.continuous ha hl
  obtain ⟨hD,hiD⟩ := annulus_pair_time_swap hn hf.continuous hb hl
  rw [hA,hD]
  have hMass : (∫ x, V x ∂weighted ρ) = ∫ x,f (radial n x) ∂area := by
    rw [weighted_integral_eq_mul h]
    unfold round
    exact integral_map (continuous_radial n).measurable.aemeasurable hf.continuous.aestronglyMeasurable
  rw [hMass]
  have hiF : Integrable (fun x => f (radial n x)) area :=
    (hf.continuous.comp (continuous_radial n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := integral_mono_ae hiA ((hiD.const_mul 2).add (hiF.const_mul (4096*l*B)))
    (ae_of_all area fun x => by
      have hR := actual_annulus_angle_row hn h hl hf hF hB hJ x
      have hp := mul_le_mul_of_nonneg_left hR (hF (radial n x) (norm_radial x))
      change _ ≤ 2*(f (radial n x)*(∫ t in l/2..l, annulusRotationRow hn f b t x)) +
        (4096*l*B)*f (radial n x)
      linarith only [hp])
  change _ ≤ ∫ x, 2*(f (radial n x)*(∫ t in l/2..l, annulusRotationRow hn f b t x)) +
    (4096*l*B)*f (radial n x) ∂area at hi
  rw [integral_add (hiD.const_mul 2) (hiF.const_mul (4096*l*B)),integral_const_mul,
    integral_const_mul] at hi
  exact hi

end YauGap.Recovery
