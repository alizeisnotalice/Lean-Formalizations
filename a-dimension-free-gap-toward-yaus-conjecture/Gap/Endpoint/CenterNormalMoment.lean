module

public import Gap.Endpoint.CenterRotationComposition
public import Gap.Endpoint.ConditionalProjection
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry InnerProductSpace
open scoped Topology InnerProductSpace

variable {n : ℕ}

/-- Scalar mass and unnormalized Hilbert–Schmidt moment at the intermediate
center of (P:25), with pullback along the actual heat rotation. -/
def centerNormalMass (hn : 0 < n) (t : ℝ) (w : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ g : RoundRotationGroup n, w ((g : End n) x) ∂(roundRotationHeatLaw n hn).law t

def centerNormalMoment (hn : 0 < n) (t : ℝ) (w : Amb n → ℝ) (B : Amb n → End n)
    (x : Amb n) : TensorCoordinates n :=
  ∫ g : RoundRotationGroup n, w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x)
    ∂(roundRotationHeatLaw n hn).law t

/-- Hilbert–Schmidt pairing is unchanged when both factors are pulled back,
and the second pullback relative to the first uses (b a^{-1}). -/
theorem center_inner_relative {B : Amb n → End n}
    (hB : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ)
    (x : Amb n) (a b : RoundRotationGroup n) :
    ⟪Geometry.tensorCoordinates (rotateTensor a B x), Geometry.tensorCoordinates (rotateTensor b B x)⟫_ℝ =
      ⟪Geometry.tensorCoordinates (B ((a : End n) x)),
        Geometry.tensorCoordinates (rotateTensor (b*a⁻¹) B ((a : End n) x))⟫_ℝ := by
  have hSym (g : RoundRotationGroup n) (z u v : Amb n) :
      ⟪rotateTensor g B z u, v⟫_ℝ = ⟪u, rotateTensor g B z v⟫_ℝ := by
    calc
      _ = ⟪v, rotateTensor g B z u⟫_ℝ := real_inner_comm _ _
      _ = ⟪(g : End n) v, B ((g : End n) z) ((g : End n) u)⟫_ℝ :=
        rotateTensor_pair g B z v u
      _ = ⟪(g : End n) u, B ((g : End n) z) ((g : End n) v)⟫_ℝ :=
        (real_inner_comm _ _).trans (hB _ _ _)
      _ = _ := (rotateTensor_pair g B z u v).symm
  rw [tensor_inner_eq_trace _ _ (hSym b x),
    tensor_inner_eq_trace _ _ (hSym (b*a⁻¹) ((a : End n) x))]
  let A := Unitary.linearIsometryEquiv a
  let L := A.toLinearEquiv
  let T := (rotateTensor b B x).comp (rotateTensor a B x)
  have hEq : (rotateTensor (b*a⁻¹) B ((a : End n) x)).comp (B ((a : End n) x)) =
      (a : End n) * T * (star a : End n) := by
    ext1 y
    change (star (b*a⁻¹) : End n)
      (B (((b*a⁻¹ : RoundRotationGroup n) : End n) ((a : End n) x))
        (((b*a⁻¹ : RoundRotationGroup n) : End n) (B ((a : End n) x) y))) = _
    have hμ (z : Amb n) : ((b*a⁻¹ : RoundRotationGroup n) : End n) z = (b : End n) (A.symm z) := rfl
    rw [show (((b*a⁻¹ : RoundRotationGroup n) : End n) ((a : End n) x)) = (b : End n) x by
      change ((b*a⁻¹ : RoundRotationGroup n) : End n) (A x) = _
      rw [hμ,A.symm_apply_apply]]
    change (star (b*a⁻¹) : End n) (B ((b : End n) x)
      (((b*a⁻¹ : RoundRotationGroup n) : End n) (B (A x) y))) =
        A ((star b : End n) (B ((b : End n) x)
          ((b : End n) (A.symm (B (A x) (A (A.symm y)))))))
    rw [hμ, A.apply_symm_apply]
    have hstar : star (((b*a⁻¹ : RoundRotationGroup n) : End n)) =
        (a : End n) * (star b : End n) := by
      rw [Submonoid.coe_mul, star_mul, ← Unitary.coe_star, ← Unitary.star_eq_inv a, star_star]
    simp only [Submonoid.coe_mul] at hstar
    rw [hstar]
    rfl
  rw [hEq]
  have hconj : ((a : End n) * T * (star a : End n)).toLinearMap = L.conj T.toLinearMap := by
    ext1 y
    rfl
  rw [hconj, LinearMap.trace_conj']

/-- The (p² − ‖N‖²) appearing in the conditional-variance argument
is exactly the rotational angular integral at double time. The formula
uses the actual weighted tensor field at both endpoints. -/
theorem actual_center_normal_variance_composition_bounded (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Measurable w) (hB : Continuous B)
    {M : ℝ} (hW : ∀ x, ‖x‖ = Real.sqrt n → |w x| ≤ M)
    (hSym : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ) :
    (∫ x, centerNormalMass hn t w x ^ 2 - ‖centerNormalMoment hn t w B x‖ ^ 2 ∂round n) =
      ∫ x, ∫ g : RoundRotationGroup n,
        w x * w ((g : End n) x) * (1 -
          ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ)
        ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n := by
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let G := RoundRotationGroup n
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let _ : IsFiniteMeasure (μ.prod μ) := ⟨by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite (μ.prod μ) := IsFiniteMeasure.toSigmaFinite _
  let _ : SFinite (μ.prod μ) := inferInstance
  let angle : Amb n × G → ℝ := fun (x,g) => 1 -
    ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ
  let F : Amb n × G → ℝ := fun (x,g) =>
    w x * w ((g : End n) x) * angle (x,g)
  have hcTC : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hact : Continuous (fun q : Amb n × G => (q.2 : End n) q.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  have hBrot : Continuous (fun q : Amb n × G => rotateTensor q.2 B q.1) := by
    unfold rotateTensor
    have hEnd : Continuous (fun q : Amb n × G => (q.2 : End n)) :=
      continuous_subtypeVal.comp continuous_snd
    exact (((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hEnd).mul
      (hB.comp hact)).mul hEnd
  have hAngle : Continuous angle :=
    continuous_const.sub ((hcTC.comp (hB.comp continuous_fst)).inner (hcTC.comp hBrot))
  have hMeas : Measurable F :=
    ((hw.comp measurable_fst).mul (hw.comp hact.measurable)).mul hAngle.measurable
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  have hS : IsCompact S := isCompact_sphere _ _
  have hP := hS.prod (isCompact_univ : IsCompact (univ : Set G))
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hAngle.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (g : G) : |F (x,g)| ≤ M^2 * C := by
    have hg : ‖(g : End n) x‖ = Real.sqrt n := by rwa [Unitary.norm_map]
    have hC' : |angle (x,g)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact hC (x,g) ⟨by simpa [S, Metric.mem_sphere] using hx,mem_univ _⟩
    have hM : 0 ≤ M := (abs_nonneg _).trans (hW x hx)
    change |w x * w ((g : End n) x) * angle (x,g)| ≤ _
    rw [abs_mul, abs_mul,pow_two]
    exact mul_le_mul
      (mul_le_mul (hW x hx) (hW _ hg) (abs_nonneg _) hM) hC' (abs_nonneg _) (mul_nonneg hM hM)
  rw [← actual_round_center_rotation_composition_bounded hn ht hMeas hBound]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  let d := fun g : G => w ((g : End n) x)
  let m := fun g : G => d g • Geometry.tensorCoordinates (rotateTensor g B x)
  let Ξ := fun p : G × G => d p.1 * d p.2 - ⟪m p.1,m p.2⟫_ℝ
  have hd : Measurable d := hw.comp (continuous_subtypeVal.clm_apply continuous_const).measurable
  have hContM := hcTC.comp (continuous_rotateTensor hB x)
  have hm : Measurable m := hd.smul hContM.measurable
  obtain ⟨C₀,hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hContM.continuousOn
  let C' := max 0 C₀
  have hC' : 0 ≤ C' := le_max_left _ _
  have hdm (g : G) : ‖d g‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hW _ (by rwa [Unitary.norm_map])
  have hM : 0 ≤ M := (norm_nonneg _).trans (hdm 1)
  have hmm (g : G) : ‖m g‖ ≤ M * C' := by
    change ‖d g • Geometry.tensorCoordinates (rotateTensor g B x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hdm g) ((hC₀ g (mem_univ _)).trans (le_max_right _ _))
      (norm_nonneg _) hM
  have hΞm : Measurable Ξ := ((hd.comp measurable_fst).mul (hd.comp measurable_snd)).sub
    ((hm.comp measurable_fst).inner (hm.comp measurable_snd))
  have hΞ : Integrable Ξ (μ.prod μ) := by
    refine Integrable.of_bound hΞm.aestronglyMeasurable (M*M + (M*C')*(M*C')) ?_
    exact Eventually.of_forall fun p =>
      (norm_sub_le _ _).trans (add_le_add
        (by
          rw [norm_mul]
          exact mul_le_mul (hdm _) (hdm _) (norm_nonneg _) hM)
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul (hmm _) (hmm _) (norm_nonneg _) (mul_nonneg hM hC'))))
  have hdi := Integrable.of_bound (μ := μ) hd.aestronglyMeasurable M (Eventually.of_forall hdm)
  have hmi := Integrable.of_bound (μ := μ) hm.aestronglyMeasurable (M*C') (Eventually.of_forall hmm)
  have heq (a b : G) : F ((a : End n) x, b*a⁻¹) = Ξ (a,b) := by
    have hr : ((b*a⁻¹ : G) : End n) ((a : End n) x) = (b : End n) x := by
      change (b : End n) ((Unitary.linearIsometryEquiv a).symm ((Unitary.linearIsometryEquiv a) x)) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    change w ((a : End n) x) * w (((b*a⁻¹ : G) : End n) ((a : End n) x)) * (1 -
      ⟪Geometry.tensorCoordinates (B ((a : End n) x)),
        Geometry.tensorCoordinates (rotateTensor (b*a⁻¹) B ((a : End n) x))⟫_ℝ) =
        d a * d b - ⟪m a,m b⟫_ℝ
    rw [hr, ← center_inner_relative hSym, show m a = d a • Geometry.tensorCoordinates (rotateTensor a B x) from rfl,
      show m b = d b • Geometry.tensorCoordinates (rotateTensor b B x) from rfl,
      real_inner_smul_left, real_inner_smul_right]
    unfold d
    ring
  have hPair :
      (∫ p : G × G, F ((p.1 : End n) x, p.2*p.1⁻¹) ∂μ.prod μ) =
        ∫ a, ∫ b, Ξ (a,b) ∂μ ∂μ := by
    rw [← integral_prod _ hΞ]
    exact integral_congr_ae (Eventually.of_forall fun p => heq p.1 p.2)
  have hInn (a : G) : (∫ b, Ξ (a,b) ∂μ) =
      d a * (∫ b, d b ∂μ) - ⟪m a, ∫ b, m b ∂μ⟫_ℝ := by
    change (∫ b, d a * d b - ⟪m a,m b⟫_ℝ ∂μ) = _
    have hi : Integrable (fun b => ⟪m a,m b⟫_ℝ) μ := (innerSL ℝ (m a)).integrable_comp hmi
    rw [integral_sub (hdi.const_mul _) hi,
      integral_const_mul, integral_inner hmi (m a)]
  change (∫ a, d a ∂μ)^2 - ‖∫ a, m a ∂μ‖^2 =
    ∫ p : G × G, F ((p.1 : End n) x, p.2*p.1⁻¹) ∂μ.prod μ
  rw [hPair]
  simp_rw [hInn]
  have hInt₂ := ((innerSL ℝ (∫ b, m b ∂μ)).integrable_comp hmi)
  have hInt₃ : Integrable (fun a => ⟪m a, ∫ b, m b ∂μ⟫_ℝ) μ := by
    apply hInt₂.congr
    exact Eventually.of_forall fun a => (real_inner_comm (m a) (∫ b, m b ∂μ))
  rw [integral_sub (hdi.mul_const _) hInt₃, integral_mul_const]
  have hInnerComm : (∫ a, ⟪m a, ∫ b, m b ∂μ⟫_ℝ ∂μ) =
      ∫ a, ⟪∫ b, m b ∂μ, m a⟫_ℝ ∂μ :=
    integral_congr_ae (Eventually.of_forall fun a => real_inner_comm _ _)
  rw [hInnerComm, integral_inner hmi, real_inner_self_eq_norm_sq, pow_two]

theorem actual_center_normal_variance_composition (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Continuous w) (hB : Continuous B)
    (hSym : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ) :
    (∫ x, centerNormalMass hn t w x ^ 2 - ‖centerNormalMoment hn t w B x‖ ^ 2 ∂round n) =
      ∫ x, ∫ g : RoundRotationGroup n,
        w x * w ((g : End n) x) * (1 -
          ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ)
        ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hw.continuousOn
  exact actual_center_normal_variance_composition_bounded hn ht hw.measurable hB
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hM x (by simpa [Metric.mem_sphere] using hx)) hSym

theorem centerNormalMass_continuous (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} (hw : Continuous w) :
    Continuous (centerNormalMass hn t w) := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K _ => measure_lt_top μ K⟩
  have hw' : Continuous (Function.uncurry (fun (x : Amb n) (g : RoundRotationGroup n) =>
      w ((g : End n) x))) :=
    hw.comp ((continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst)
  change Continuous (fun x => ∫ g : RoundRotationGroup n, w ((g : End n) x) ∂μ)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hw' isCompact_univ

theorem centerNormalMoment_continuous (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Continuous w) (hB : Continuous B) :
    Continuous (centerNormalMoment hn t w B) := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasureOnCompacts μ := ⟨fun K _ => measure_lt_top μ K⟩
  have hEnd : Continuous (fun q : Amb n × RoundRotationGroup n => (q.2 : End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hArg := hEnd.clm_apply (continuous_fst (X := Amb n))
  have hBrot : Continuous (fun q : Amb n × RoundRotationGroup n => rotateTensor q.2 B q.1) :=
    ((((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hEnd).mul
      (hB.comp hArg)).mul hEnd)
  have hcTC : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hw' : Continuous (Function.uncurry (fun (x : Amb n) (g : RoundRotationGroup n) =>
      w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x))) :=
    (hw.comp hArg).smul (hcTC.comp hBrot)
  change Continuous (fun x => ∫ g : RoundRotationGroup n,
    w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x) ∂μ)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hw' isCompact_univ

theorem centerNormalMass_measurable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} (hw : Measurable w) : Measurable (centerNormalMass hn t w) := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  have hAct : Continuous (fun p : Amb n × RoundRotationGroup n => (p.2 : End n) p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  exact ((hw.comp hAct.measurable).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem centerNormalMoment_measurable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Measurable w) (hB : Continuous B) :
    Measurable (centerNormalMoment hn t w B) := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  have hEnd : Continuous (fun q : Amb n × RoundRotationGroup n => (q.2 : End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hArg := hEnd.clm_apply (continuous_fst (X := Amb n))
  have hBrot : Continuous (fun q : Amb n × RoundRotationGroup n => rotateTensor q.2 B q.1) :=
    ((((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hEnd).mul
      (hB.comp hArg)).mul hEnd)
  have hcTC : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hw' := (hw.comp hArg.measurable).smul ((hcTC.comp hBrot).measurable)
  exact (hw'.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem centerNormalMoment_norm_le_mass_bounded (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Measurable w) (hB : Continuous B)
    {M₀ : ℝ} (hW₀ : ∀ x, ‖x‖ = Real.sqrt n → |w x| ≤ M₀)
    (hSym : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ)
    (hw₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hB₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖Geometry.tensorCoordinates (B x)‖ ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖centerNormalMoment hn t w B x‖ ≤ centerNormalMass hn t w x := by
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let M := fun g : RoundRotationGroup n => w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x)
  have hW : Measurable (fun g : RoundRotationGroup n => w ((g : End n) x)) :=
    hw.comp (continuous_subtypeVal.clm_apply continuous_const).measurable
  have hTC : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hM : Measurable M := hW.smul (hTC.comp (continuous_rotateTensor hB x)).measurable
  have hPoint (g : RoundRotationGroup n) : ‖M g‖ ≤ w ((g : End n) x) := by
    have hgx : ‖(g : End n) x‖ = Real.sqrt n := by rwa [Unitary.norm_map]
    have hEq := center_inner_relative hSym x g g
    rw [mul_inv_cancel, real_inner_self_eq_norm_sq,
      show rotateTensor (1 : RoundRotationGroup n) B ((g : End n) x) = B ((g : End n) x) by
        simp [rotateTensor], real_inner_self_eq_norm_sq] at hEq
    have hNorm := congrArg Real.sqrt hEq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hNorm
    change ‖w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g B x)‖ ≤ w ((g : End n) x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ _ hgx), hNorm]
    exact mul_le_of_le_one_right (hw₀ _ hgx) (hB₁ _ hgx)
  have hbound (g : RoundRotationGroup n) : ‖w ((g : End n) x)‖ ≤ M₀ := by
    rw [Real.norm_eq_abs]
    exact hW₀ _ (by rwa [Unitary.norm_map])
  have hI : Integrable M μ := Integrable.of_bound hM.aestronglyMeasurable M₀
    (Eventually.of_forall fun g => (hPoint g).trans ((le_abs_self _).trans (hbound g)))
  have hW' : Integrable (fun g : RoundRotationGroup n => w ((g : End n) x)) μ :=
    Integrable.of_bound hW.aestronglyMeasurable M₀ (Eventually.of_forall hbound)
  change ‖∫ g, M g ∂μ‖ ≤ ∫ g, w ((g : End n) x) ∂μ
  exact (norm_integral_le_integral_norm _).trans (integral_mono hI.norm hW' hPoint)

/-- The exceptional-center volume bound with the actual unnormalized
rotation moments and the actual double-time angle. In particular the
factor (t^2/(eta s)^2) has no hidden dimension or heat constant. -/
theorem actual_exceptional_projection_center_volume_bounded (hn : 0 < n) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Measurable w) (hB : Continuous B)
    {M : ℝ} (hW : ∀ x, ‖x‖ = Real.sqrt n → |w x| ≤ M)
    (hSym : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ)
    (hw₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hB₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖Geometry.tensorCoordinates (B x)‖ ≤ 1) :
    let p := centerNormalMass hn t w
    let N := centerNormalMoment hn t w B
    let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
    (round n).real D ≤ (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n) / a^2 := by
  let p := centerNormalMass hn t w
  let N := centerNormalMoment hn t w B
  let R := fun x => p x - ‖N x‖ ^ 2 / p x
  let D := {x | a < R x}
  let cost := fun x => p x ^ 2 - ‖N x‖ ^ 2
  have hp : Measurable p := centerNormalMass_measurable hn ht hw
  have hN : Measurable N := centerNormalMoment_measurable hn ht hw hB
  have hD : MeasurableSet D := measurableSet_lt measurable_const
    (hp.sub ((hN.norm.pow measurable_const).div hp))
  have hcost : Measurable cost := (hp.pow measurable_const).sub (hN.norm.pow measurable_const)
  have hc₀ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ cost x := by
    have h := centerNormalMoment_norm_le_mass_bounded hn ht hw hB hW hSym hw₀ hB₁ hx
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hdom : ∀ᵐ x ∂round n, D.indicator (fun _ => a^2) x ≤ cost x := by
    filter_upwards [round_support n] with x hx
    by_cases hxD : x ∈ D
    · have hNx := centerNormalMoment_norm_le_mass_bounded hn ht hw hB hW hSym hw₀ hB₁ hx
      have hp₀ : 0 ≤ p x := (norm_nonneg _).trans hNx
      have hR₁ : R x ≤ p x := sub_le_self _ (div_nonneg (sq_nonneg _) hp₀)
      have hR₀ : a < R x := hxD
      have hpPos : 0 < p x := ha.trans (hR₀.trans_le hR₁)
      have hProd : p x * R x = cost x := by
        unfold R cost
        field_simp [hpPos.ne']
      rw [indicator_of_mem hxD, ← hProd, pow_two]
      exact mul_le_mul (hR₀.le.trans hR₁) hR₀.le ha.le hp₀
    · rw [indicator_of_notMem hxD]
      exact hc₀ x hx
  have hCostInt : Integrable cost (round n) := by
    refine Integrable.of_bound hcost.aestronglyMeasurable (M^2) ?_
    filter_upwards [round_support n] with x hx
    let μ := (roundRotationHeatLaw n hn).law t
    let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
    have hPx : ‖p x‖ ≤ M := by
      change ‖∫ g : RoundRotationGroup n, w ((g : End n) x) ∂μ‖ ≤ M
      calc
        _ ≤ ∫ g : RoundRotationGroup n, (fun g => ‖w ((g : End n) x)‖) g ∂μ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : RoundRotationGroup n, M ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const M) (Eventually.of_forall fun g => by
              change ‖w ((g : End n) x)‖ ≤ M
              rw [Real.norm_eq_abs]
              exact hW _ (by rwa [Unitary.norm_map]))
        _ = M := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (hc₀ x hx)]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      (pow_le_pow_left₀ (norm_nonneg _) hPx 2)
  have hI := integral_mono_ae ((integrable_const (a^2)).indicator hD) hCostInt hdom
  rw [integral_indicator_const _ hD, smul_eq_mul, mul_comm] at hI
  change (round n).real D ≤ _
  rw [← actual_center_normal_variance_composition_bounded hn ht hw hB hW hSym]
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by
    change _ ≤ ∫ x, cost x ∂round n
    simpa only [mul_comm] using hI)

theorem actual_exceptional_projection_center_volume (hn : 0 < n) {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a)
    {w : Amb n → ℝ} {B : Amb n → End n} (hw : Continuous w) (hB : Continuous B)
    (hSym : ∀ x u v, ⟪B x u, v⟫_ℝ = ⟪u, B x v⟫_ℝ)
    (hw₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hB₁ : ∀ x, ‖x‖ = Real.sqrt n → ‖Geometry.tensorCoordinates (B x)‖ ≤ 1) :
    let p := centerNormalMass hn t w
    let N := centerNormalMoment hn t w B
    let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
    (round n).real D ≤ (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (B x), Geometry.tensorCoordinates (rotateTensor g B x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law (2*t) ∂round n) / a^2 := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hw.continuousOn
  exact actual_exceptional_projection_center_volume_bounded hn ht ha hw.measurable hB
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hM x (by simpa [Metric.mem_sphere] using hx))
    hSym hw₀ hB₁

end YauGap.Endpoint
