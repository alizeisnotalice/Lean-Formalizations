module

public import Gap.Core.Comparison.Identity

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Comparison YauGap.Transfer YauGap.Selection

/-- Actual mixed angular integral as an ambient rotation integral with
both original source densities. -/
theorem actual_angular_rotation_integral {n : ℕ} {ρ F W : Amb n → ℝ}
    {A : Amb n → End n} {D : Test n} (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (l : ℝ) (hD : Observable D) (hF : Charge F) (hW : Charge W) :
    onAngles hn l ρ F W D =
      ∫ p, signedPair (ρ*F) (ρ*W) D p ∂(round n).prod (tensorHeatLaw n hn l.toNNReal) := by
  let S := Metric.sphere (0 : Amb n) 1
  let L := roundRotationHeatLaw n hn
  let μ := L.law l
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn l.toNNReal
  let : IsFiniteMeasure μ := inferInstance
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let ω := Rotation.sphericalProbability (Amb n)
  let ρ₀ : S → ℝ := ρ ∘ radial n
  let φ : S × TensorRotationGroup n → Amb n × TensorRotationGroup n := Prod.map (radial n) id
  have hφ : Measurable φ := (continuous_radial n).measurable.prodMap measurable_id
  have hmap : (ω.prod μ).map φ = (round n).prod (tensorHeatLaw n hn l.toNNReal) := by
    rw [← Measure.map_prod_map ω μ (continuous_radial n).measurable measurable_id, Measure.map_id]
    rfl
  have hi : AEStronglyMeasurable (signedPair (ρ*F) (ρ*W) D)
      ((round n).prod (tensorHeatLaw n hn l.toNNReal)) :=
    (signed_measurable ((rho_charge p pair).mul hF) ((rho_charge p pair).mul hW) hD).aestronglyMeasurable
  have hi' : AEStronglyMeasurable (signedPair (ρ*F) (ρ*W) D) ((ω.prod μ).map φ) := by
    rwa [hmap]
  rw [← hmap, integral_map hφ.aemeasurable hi']
  have hρm : Measurable ρ₀ := (pair.1.continuous.comp (continuous_radial n)).measurable
  have hρ₀ (x : S) : 0 ≤ ρ₀ x := (pair.2.2.2 (radial n x) (norm_radial x)).1.le
  change (∫ a, F (radial n a.1)*W (radial n (L.roundRotation a.2 a.1))*D (radial n a.1) a.2
      ∂weightedRotationMeasure ω μ (fun g x => L.roundRotation g x) ρ₀) =
    ∫ a, signedPair (ρ*F) (ρ*W) D (radial n a.1,a.2) ∂ω.prod μ
  rw [integral_weightedRotationMeasure ω μ _ ρ₀ hρm (roundRotation_measurable L) hρ₀]
  apply integral_congr_ae
  apply ae_of_all
  rintro ⟨x,g⟩
  have hx : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
    change (g : End n) (Real.sqrt n • x.val) = Real.sqrt n • (g : End n) x.val
    exact map_smul _ _ _
  simp only [signedPair,Pi.mul_apply,hx,ρ₀,Function.comp_def]
  ring

set_option maxHeartbeats 900000 in
/-- Both genuine angular losses are bounded by the matching scalar heat
pairing, for arbitrary bounded nonnegative Borel charges. -/
theorem actual_angles_le_scalar {n : ℕ} {ρ F W : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {l : ℝ} (hl : 0 < l) (hF : Charge F) (hW : Charge W) :
    let B := ∫ x, F x * heatApply (kernel n) l (ρ*W) x ∂weighted ρ
    RoundNormal.angularI n hn ρ A l (F ∘ radial n) (W ∘ radial n) ∈ Icc 0 B ∧
    RoundNormal.angularIHat n hn ρ A l (F ∘ radial n) (W ∘ radial n) ∈ Icc 0 B := by
  let D₁ : Test n := fun _ _ => 1
  let : IsProbabilityMeasure (tensorHeatLaw n hn l.toNNReal) := tensorHeatLaw_probability hn _
  let : IsFiniteMeasure (tensorHeatLaw n hn l.toNNReal) := inferInstance
  let : SigmaFinite (tensorHeatLaw n hn l.toNNReal) := IsFiniteMeasure.toSigmaFinite _
  let : SFinite (tensorHeatLaw n hn l.toNNReal) := inferInstance
  let μ := (round n).prod (tensorHeatLaw n hn l.toNNReal)
  let f := ρ*F
  let w := ρ*W
  have hf : Charge f := (rho_charge p pair).mul hF
  have hw : Charge w := (rho_charge p pair).mul hW
  have hD₁ : Observable D₁ := ⟨continuous_const,fun _ _ _ => zero_le_one,fun _ _ _ => rfl⟩
  have hS : ∀ᵐ z ∂μ, ‖(z : Amb n × TensorRotationGroup n).1‖ = Real.sqrt n :=
    measurePreserving_fst.quasiMeasurePreserving.ae (round_support n)
  obtain ⟨Mf,hMf⟩ := hf.bdd
  obtain ⟨Mw,hMw⟩ := hw.bdd
  have hI {D : Test n} (hD : Observable D)
      (hb : ∀ x, ‖x‖ = Real.sqrt n → ∀ g, D x g ≤ 1) :
      Integrable (signedPair f w D) μ := by
    apply Integrable.of_bound (signed_measurable hf hw hD).aestronglyMeasurable (Mf*Mw)
    filter_upwards [hS] with z hx
    obtain ⟨x,g⟩ := z
    have hy : ‖(g : End n) x‖ = Real.sqrt n := by rw [Unitary.norm_map,hx]
    simp only [signedPair,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hD.pos x hx g)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hb x hx g)).trans
      (mul_le_mul (hMf x hx) (hMw _ hy) (abs_nonneg _) ((abs_nonneg _).trans (hMf x hx)))
  have hOne : (∫ z, signedPair f w D₁ z ∂μ) =
      ∫ x, F x * heatApply (kernel n) l w x ∂weighted ρ := by
    rw [show μ = (round n).prod (tensorHeatLaw n hn l.toNNReal) from rfl,
      integral_prod _ (hI hD₁ (fun _ _ _ => le_rfl)),
      weighted_integral_eq_mul pair]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    simp only [signedPair,D₁,mul_one,integral_const_mul]
    have he : (∫ g : TensorRotationGroup n, w ((g : End n) x) ∂tensorHeatLaw n hn l.toNNReal) =
        heatApply (kernel n) l w x := borel_orbit hn hl hw.meas hx
    rw [he]
    simp only [f,Pi.mul_apply,mul_assoc]
  have hB {D : Test n} (hD : Observable D)
      (hb : ∀ x, ‖x‖ = Real.sqrt n → ∀ g, D x g ≤ 1) :
      onAngles hn l ρ F W D ∈ Icc 0 (∫ x, F x*heatApply (kernel n) l w x ∂weighted ρ) := by
    rw [actual_angular_rotation_integral hn p pair l hD hF hW,← hOne]
    refine ⟨integral_nonneg_of_ae ?_,integral_mono_ae (hI hD hb) (hI hD₁ (fun _ _ _ => le_rfl)) ?_⟩
    · filter_upwards [hS] with z hz using (signed_nonneg hf hw hD z hz).1
    · filter_upwards [hS] with z hz
      apply mul_le_mul_of_nonneg_left (hb z.1 hz z.2)
      exact mul_nonneg (hf.pos _ hz) (hw.pos _ (by rw [Unitary.norm_map,hz]))
  obtain ⟨h₁,h₂⟩ := onAngles_eq (F := F) (W := W) hn pair l
  exact ⟨h₁ ▸ hB (tangent_obs hn pair) (fun _ hx g => (losses_range hn pair hx g).1.2),
    h₂ ▸ hB (exterior_obs hn pair) (fun _ hx g => (losses_range hn pair hx g).2.2)⟩

end YauGap.Moving
