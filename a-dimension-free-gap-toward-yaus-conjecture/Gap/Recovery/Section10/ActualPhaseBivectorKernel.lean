module
public import Gap.Endpoint.TransferAngularKernel
public import Gap.Recovery.BorelNormalHeat
public import Gap.Core.Comparison.Pointwise

@[expose] public noncomputable section
namespace YauGap.Endpoint
open Filter Set MeasureTheory TensorProduct InnerProductSpace Geometry Heat RoundNormal Selection Recovery Moving
open scoped InnerProductSpace TensorProduct ContDiff ENNReal
variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}
theorem round_pair_kernel_row_borel (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {g : Amb n → ℝ} (hg : Measurable g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫ y, Heat.kernel n t x y * g y ∂weighted ρ) =
      ∫ r : RoundRotationGroup n, ρ ((r : End n) x) * g ((r : End n) x)
        ∂(roundRotationHeatLaw n hn).law t := by
  have hF : Measurable (fun y => ρ y*g y) := h.1.continuous.measurable.mul hg
  have hRot := roundRotationHeat_integral_scalar hn ht hx hF.aestronglyMeasurable
  rw [weighted_integral_eq_mul h]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hRot.symm
  change ρ y*(Heat.kernel n t x y*g y) = Heat.kernel n t x y*(ρ y*g y)
  ring

/-- Integrating the scalar pair kernel against the actual probability
density is the same as drawing a heat rotation between its endpoints. -/
theorem round_pair_kernel_eq_weighted_rotations_borel (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {f : Amb n × Amb n → ℝ} (hf : Measurable f) {M:ℝ}
    (hfb : ∀x y,‖x‖=Real.sqrt n→‖y‖=Real.sqrt n→|f (x,y)|≤M) :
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
  have hJ : Measurable J :=
    ((h.1.continuous.measurable.comp hX.measurable).mul (h.1.continuous.measurable.comp hY.measurable)).mul (hf.comp (hX.measurable.prodMk hY.measurable))
  obtain ⟨D⟩:=exists_roundDensityBounds h.1.continuous (fun x hx=>(h.2.2.2 x hx).1)
  have hJint : Integrable J (σ.prod μ) := by
    apply Integrable.of_bound hJ.aestronglyMeasurable (D.upper^2*M)
    apply ae_of_all
    intro z
    change |J z|≤_
    unfold J ρ₀
    rw [abs_mul,abs_mul,abs_of_nonneg (hρ₀ z.1),abs_of_nonneg (hρ₀ (R z))]
    exact (mul_le_mul (mul_le_mul (D.le_upper _ (norm_radial z.1)) (D.le_upper _ (norm_radial (R z)))
      (hρ₀ (R z)) (hρ₀ z.1 |>.trans (D.le_upper _ (norm_radial z.1)))) (hfb _ _ (norm_radial z.1) (norm_radial (R z)))
      (abs_nonneg _) (mul_nonneg (hρ₀ z.1 |>.trans (D.le_upper _ (norm_radial z.1))) (hρ₀ z.1 |>.trans (D.le_upper _ (norm_radial z.1))))).trans_eq (by rw [pow_two])
  have hKF : Measurable (fun p : Amb n × Amb n => Heat.kernel n t p.1 p.2*f p) :=
    (Heat.kernel_smooth hn ht).continuous.measurable.mul hf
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
      have hp : Measurable (fun y => f (radial n x,y)) := hf.comp (measurable_const.prodMk measurable_id)
      rw [round_pair_kernel_row_borel hn h ht hp (norm_radial x)]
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
theorem round_normal_trace_angle_kernel_eq_angularIHat_borel (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {F G : Amb n → ℝ} (hF : Measurable F) (hG : Measurable G) {M N:ℝ}
    (hFb:∀x,‖x‖=Real.sqrt n→|F x|≤M)(hGb:∀x,‖x‖=Real.sqrt n→|G x|≤N) :
    (∫ x, F x * (∫ y, Heat.kernel n t x y * G y * roundNormalTraceAngle n A x y ∂weighted ρ)
      ∂weighted ρ) =
      RoundNormal.angularIHat n hn ρ A t (F ∘ radial n) (G ∘ radial n) := by
  let f (p : Amb n × Amb n) := F p.1*G p.2*roundNormalTraceAngle n A p.1 p.2
  have hf : Measurable f := ((hF.comp measurable_fst).mul (hG.comp measurable_snd)).mul
    (roundNormalTraceAngle_continuous h.2.1.continuous).measurable
  have hfb (x y:Amb n)(hx:‖x‖=Real.sqrt n)(hy:‖y‖=Real.sqrt n):|f (x,y)|≤M*N:=by
    obtain ⟨p,ν,_,hS⟩:=smoothPair_normal_sampling hn h
    let X:{x : Amb n // ‖x‖=Real.sqrt n}:=⟨x,hx⟩
    have hSx:=hS X
    have he:=Comparison.exterior_avg (p X) (ν X) hSx.2.1 hSx.2.2.2 y
    have hp:0≤roundNormalTraceAngle n A x y:=by
      rw [he]
      exact Finset.sum_nonneg fun i _=>mul_nonneg (hSx.1 i)
        (projectedLineGap_and_normal_CS hn h hy (norm_sphereBivector hn hx (hSx.2.2.1 i).1 (hSx.2.2.1 i).2) 0).1
    have hb:roundNormalTraceAngle n A x y≤1:=by
      rw [he,←hSx.2.1]
      exact Finset.sum_le_sum fun i _=>mul_le_of_le_one_right (hSx.1 i)
        (projectedLineGap_and_normal_CS hn h hy (norm_sphereBivector hn hx (hSx.2.2.1 i).1 (hSx.2.2.1 i).2) 0).2.1
    unfold f
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb).trans
      (mul_le_mul (hFb x hx) (hGb y hy) (abs_nonneg _) ((abs_nonneg (F x)).trans (hFb x hx)))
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
      rw [round_pair_kernel_eq_weighted_rotations_borel hn h ht hf hfb]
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
