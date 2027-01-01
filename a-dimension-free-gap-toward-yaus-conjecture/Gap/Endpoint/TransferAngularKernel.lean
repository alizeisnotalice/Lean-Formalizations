module

public import Gap.Endpoint.TransferNormalTrace
public import Gap.Angular.RotationScalarHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter Set MeasureTheory TensorProduct InnerProductSpace Geometry Heat RoundNormal
open scoped InnerProductSpace TensorProduct ContDiff ENNReal

variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}

theorem roundNormalTraceAngle_continuous (hA : Continuous A) :
    Continuous (Function.uncurry (roundNormalTraceAngle n A)) := by
  have hR : Continuous (fun x : Amb n => (Real.sqrt (n : ℝ))⁻¹ • x) :=
    continuous_id.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  have hB : Continuous (fun x => bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • x)
      (complement A x)) := continuous_bivectorTensor (Heat.basis n) hR (continuous_complement hA)
  exact continuous_const.sub ((hB.comp continuous_fst).inner (𝕜 := ℝ) (hB.comp continuous_snd))

theorem roundNormalTraceAngle_rotation (hn : 0 < n) (x : Metric.sphere (0 : Amb n) 1)
    (g : RoundRotationGroup n) :
    roundNormalTraceAngle n A (radial n x) ((g : End n) (radial n x)) =
      RoundNormal.rotationBivectorAngle n hn A (x,g) := by
  let L := roundRotationHeatLaw n hn
  let y := L.roundRotation g x
  have hY : (g : End n) (radial n x) = radial n y := by
    change (g : End n) (Real.sqrt n • x.val) = Real.sqrt n • (g : End n) x.val
    exact map_smul _ _ _
  have hScale (z : Metric.sphere (0 : Amb n) 1) :
      (Real.sqrt (n : ℝ))⁻¹ • radial n z = z.val := by
    unfold radial
    rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne',one_smul]
  unfold roundNormalTraceAngle RoundNormal.rotationBivectorAngle
  rw [hY,hScale,hScale]

theorem round_pair_kernel_row (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {g : Amb n → ℝ} (hg : Continuous g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, Heat.kernel n t x y * g y ∂weighted ρ) =
      ∫ r : RoundRotationGroup n, ρ ((r : End n) x) * g ((r : End n) x)
        ∂(roundRotationHeatLaw n hn).law t := by
  have hF : Continuous (fun y => ρ y*g y) := h.1.continuous.mul hg
  have hRot := roundRotationHeat_integral_scalar hn ht hx hF.aestronglyMeasurable
  rw [weighted_integral_eq_mul h]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hRot.symm
  change ρ y*(Heat.kernel n t x y*g y) = Heat.kernel n t x y*(ρ y*g y)
  ring

/-- Integrating the scalar pair kernel against the actual probability
density is the same as drawing a heat rotation between its endpoints. -/
theorem round_pair_kernel_eq_weighted_rotations (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {f : Amb n × Amb n → ℝ} (hf : Continuous f) :
    let L := roundRotationHeatLaw n hn
    (∫ x, ∫ y, Heat.kernel n t x y*f (x,y) ∂weighted ρ ∂weighted ρ) =
      ∫ p, f (radial n p.1, radial n (L.roundRotation p.2 p.1))
        ∂RoundNormal.pairMeasure L ρ (Real.sqrt n) t := by
  let L := roundRotationHeatLaw n hn
  let Ω := Metric.sphere (0 : Amb n) 1
  let K := RoundRotationGroup n
  let σ := Rotation.sphericalProbability (Amb n)
  let μ := L.law t
  let τ := weighted ρ
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let _ : IsFiniteMeasure τ := inferInstance
  let _ : SigmaFinite τ := IsFiniteMeasure.toSigmaFinite _
  let _ : SFinite τ := inferInstance
  let R : Ω × K → Ω := fun p => L.roundRotation p.2 p.1
  have hR : Continuous R := by
    have ha : Continuous (fun p : Ω × K => (p.2 : End n) p.1.val) :=
      (continuous_subtypeVal.comp continuous_snd).clm_apply (continuous_subtypeVal.comp continuous_fst)
    exact ha.subtype_mk (fun p => (R p).property)
  let ρ₀ := ρ ∘ radial n
  have hρm := (h.1.continuous.comp (continuous_radial n)).measurable
  have hρ₀ (y : Ω) : 0 ≤ ρ₀ y := (h.2.2.2 (radial n y) (norm_radial y)).1.le
  have hX : Continuous (fun p : Ω × K => radial n p.1) := (continuous_radial n).comp continuous_fst
  have hY : Continuous (fun p : Ω × K => radial n (R p)) := (continuous_radial n).comp hR
  let J (p : Ω × K) : ℝ := ρ₀ p.1 * ρ₀ (R p) *
    f (radial n p.1,radial n (R p))
  have hJ : Continuous J :=
    ((h.1.continuous.comp hX).mul (h.1.continuous.comp hY)).mul (hf.comp (hX.prodMk hY))
  have hJint : Integrable J (σ.prod μ) :=
    hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hKF : Continuous (fun p : Amb n × Amb n => Heat.kernel n t p.1 p.2*f p) :=
    (Heat.kernel_smooth hn ht).continuous.mul hf
  have hRow : Measurable (fun x => ∫ y, Heat.kernel n t x y*f (x,y) ∂τ) :=
    (hKF.stronglyMeasurable.integral_prod_right').measurable
  have hIn : Measurable (fun x => ρ x*(∫ y, Heat.kernel n t x y*f (x,y) ∂τ)) :=
    h.1.continuous.measurable.mul hRow
  dsimp only
  rw [weighted_integral_eq_mul h]
  change (∫ x, ρ x*(∫ y, Heat.kernel n t x y*f (x,y) ∂τ) ∂σ.map (radial n)) = _
  rw [integral_map (continuous_radial n).measurable.aemeasurable hIn.aestronglyMeasurable]
  calc
    _ = ∫ p, J p ∂σ.prod μ := by
      rw [integral_prod _ hJint]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change ρ₀ x*(∫ y, Heat.kernel n t (radial n x) y*f (radial n x,y) ∂τ) =
        ∫ g, J (x,g) ∂μ
      have hp : Continuous (fun y => f (radial n x,y)) := hf.comp (continuous_const.prodMk continuous_id)
      rw [round_pair_kernel_row hn h ht hp (norm_radial x)]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro g
      have hy : (g : End n) (radial n x) = radial n (R (x,g)) := by
        change (g : End n) (Real.sqrt n • x.val) = Real.sqrt n • (g : End n) x.val
        exact map_smul _ _ _
      change ρ₀ x*(ρ ((g : End n) (radial n x))*f (radial n x,(g : End n) (radial n x))) = _
      rw [hy]
      change ρ₀ x * (ρ₀ (R (x,g)) * _) = ρ₀ x * ρ₀ (R (x,g)) * _
      ring
    _ = _ := by
      unfold RoundNormal.pairMeasure
      exact (integral_weightedRotationMeasure σ μ (fun g x => L.roundRotation g x) ρ₀ hρm hR.measurable hρ₀
        (fun p => f (radial n p.1, radial n (R p)))).symm

/-- The exact scalar-kernel representation of the fixed-bivector angle
in the two original endpoint weights. -/
theorem round_normal_trace_angle_kernel_eq_angularIHat (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {F G : Amb n → ℝ} (hF : Continuous F) (hG : Continuous G) :
    (∫ x, F x * (∫ y, Heat.kernel n t x y * G y * roundNormalTraceAngle n A x y ∂weighted ρ)
      ∂weighted ρ) =
      RoundNormal.angularIHat n hn ρ A t (F ∘ radial n) (G ∘ radial n) := by
  let f (p : Amb n × Amb n) := F p.1*G p.2*roundNormalTraceAngle n A p.1 p.2
  have hf : Continuous f := ((hF.comp continuous_fst).mul (hG.comp continuous_snd)).mul
    (roundNormalTraceAngle_continuous h.2.1.continuous)
  let L := roundRotationHeatLaw n hn
  calc
    _ = ∫ x, ∫ y, Heat.kernel n t x y*f (x,y) ∂weighted ρ ∂weighted ρ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change F x*(∫ y, Heat.kernel n t x y*G y*roundNormalTraceAngle n A x y ∂weighted ρ) =
        ∫ y, Heat.kernel n t x y*f (x,y) ∂weighted ρ
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change F x*(Heat.kernel n t x y*G y*roundNormalTraceAngle n A x y) =
        Heat.kernel n t x y*(F x*G y*roundNormalTraceAngle n A x y)
      ring
    _ = _ := by
      rw [round_pair_kernel_eq_weighted_rotations hn h ht hf]
      unfold RoundNormal.angularIHat
      apply integral_congr_ae
      apply Eventually.of_forall
      rintro ⟨x,g⟩
      have hy : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
        change (g : End n) (Real.sqrt n • x.val) = Real.sqrt n • (g : End n) x.val
        exact map_smul _ _ _
      change F (radial n x)*G (radial n (L.roundRotation g x))*
        roundNormalTraceAngle n A (radial n x) (radial n (L.roundRotation g x)) =
          F (radial n x)*G (radial n (L.roundRotation g x))*
            RoundNormal.rotationBivectorAngle n hn A (x,g)
      rw [← hy,roundNormalTraceAngle_rotation hn x g]

end YauGap.Endpoint
