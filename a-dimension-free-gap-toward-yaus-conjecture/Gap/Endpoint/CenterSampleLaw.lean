module

public import Gap.Endpoint.StressCenterAngle
public import Gap.Endpoint.ProjectionPairing
public import Gap.Endpoint.CenterReplacement
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set InnerProductSpace Geometry
open scoped InnerProductSpace Topology ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The heat-weighted normal-line draw at one intermediate center.
The round-rotation variable remains in the sample space. -/
structure CenterProjectionLaw (hn : 0 < n) (t : ℝ) (w : Amb n → ℝ)
    (A : Amb n → End n) (x : Amb n) where
  law : Measure (RoundRotationGroup n × Fin (n+2))
  finite : IsFiniteMeasure law
  tensor : RoundRotationGroup n × Fin (n+2) → TensorCoordinates n
  measurable : Measurable tensor
  unit : ∀ᵐ z ∂law, ‖tensor z‖ = 1
  mass : law.real univ = centerNormalMass hn t w x
  firstMoment : (∫ z, tensor z ∂law) = centerNormalMoment hn t w (complement A) x

theorem finite_sample_density_isFiniteMeasure
    {G I : Type*} [MeasurableSpace G] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    (μ : Measure G) [IsFiniteMeasure μ] {f : G × I → ℝ}
    {M : ℝ} (hfB : ∀ z, f z ≤ M) :
    IsFiniteMeasure ((μ.prod (Measure.count (α := I))).withDensity fun z => ENNReal.ofReal (f z)) := by
  let N := (Measure.count (α := I))
  have hle : (μ.prod N).withDensity (fun z => ENNReal.ofReal (f z)) ≤ ENNReal.ofReal M • (μ.prod N) := by
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (hfB z))
  refine ⟨(hle univ).trans_lt ?_⟩
  rw [smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (measure_lt_top μ _) (measure_lt_top N _))

theorem finite_sample_density_integral
    {G I E : Type*} [MeasurableSpace G] [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure G) [IsFiniteMeasure μ] {f : G × I → ℝ} (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) {V : G × I → E}
    (hV : Integrable (fun z => f z • V z) (μ.prod (Measure.count (α := I)))) :
    (∫ z, V z ∂(μ.prod (Measure.count (α := I))).withDensity (fun z => ENNReal.ofReal (f z))) =
      ∫ g, ∑ i, f (g,i) • V (g,i) ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (hf₀ z)]
  rw [integral_prod _ hV]
  simp only [integral_count]

theorem rotate_complement_normal_sum {I : Type*} [Fintype I] (g : RoundRotationGroup n)
    (x : Amb n) (p : I → ℝ) (ν : I → Amb n)
    (hB : (∑ i, p i • rankOne ℝ (ν i) (ν i)) = complement A ((g : End n) x)) :
    rotateTensor g (complement A) x =
      ∑ i, p i • rankOne ℝ ((Unitary.linearIsometryEquiv g).symm (ν i))
        ((Unitary.linearIsometryEquiv g).symm (ν i)) := by
  let E := Unitary.linearIsometryEquiv g
  have hRank (u : Amb n) :
      (star g : End n) * rankOne ℝ u u * (g : End n) =
        rankOne ℝ (E.symm u) (E.symm u) := by
    ext1 a
    change E.symm (⟪u,E a⟫_ℝ • u) = ⟪E.symm u,a⟫_ℝ • E.symm u
    rw [map_smul]
    have hh := E.inner_map_map (E.symm u) a
    rw [E.apply_symm_apply] at hh
    rw [hh]
  unfold rotateTensor
  rw [← hB, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ext1 a
  change (star g : End n) (p i • rankOne ℝ (ν i) (ν i) ((g : End n) a)) =
    p i • rankOne ℝ (E.symm (ν i)) (E.symm (ν i)) a
  rw [map_smul]
  congr 1
  exact congrArg (fun U : End n => U a) (hRank (ν i))

set_option maxHeartbeats 600000 in
/-- The sampled line is transported by the actual rotation heat and is
drawn from the actual complement at the original round point. A bounded
Borel cutoff is enough for the center law. -/
theorem actual_center_projection_law (hn : 0 < n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) {w : Amb n → ℝ} (hw : Measurable w)
    {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x ∧ w x ≤ M)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Nonempty (CenterProjectionLaw hn t w A x) := by
  obtain ⟨p,ν,hMeas,hLaw⟩ := smoothPair_normal_sampling hn h
  let K := RoundRotationGroup n
  let I := Fin (n+2)
  let μ := (roundRotationHeatLaw n hn).law t
  let _ : IsProbabilityMeasure μ := (roundRotationHeatLaw n hn).probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let N : Measure I := Measure.count
  let _ : IsFiniteMeasure N := inferInstanceAs (IsFiniteMeasure (Measure.count (α := I)))
  let _ : SigmaFinite N := IsFiniteMeasure.toSigmaFinite N
  let _ : SFinite N := inferInstance
  let Z := {y : Amb n // ‖y‖ = Real.sqrt n}
  let y (g : K) : Z := ⟨(g : End n) x, by rwa [Unitary.norm_map]⟩
  have hy : Measurable y :=
    ((continuous_subtypeVal.clm_apply continuous_const : Continuous (fun g : K => (g : End n) x))).measurable.subtype_mk
  let v (z : K × I) : Amb n := ((z.1⁻¹ : K) : End n) (ν (y z.1) z.2)
  let J (z : K × I) : TensorCoordinates n := Geometry.tensorCoordinates (rankOne ℝ (v z) (v z))
  let f (z : K × I) : ℝ := w (y z.1).val * p (y z.1) z.2
  let ξ := (μ.prod N).withDensity (fun z => ENNReal.ofReal (f z))
  have hf : Measurable f := measurable_from_prod_countable_left fun i =>
    (hw.comp (measurable_subtypeVal.comp hy)).mul ((hMeas i).1.comp hy)
  have hApp : Continuous (fun z : End n × Amb n => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hInv : Measurable (fun g : K => ((g⁻¹ : K) : End n)) :=
    measurable_subtypeVal.comp (continuous_round_rotation_inv (n := n)).measurable
  have hv : Measurable v := measurable_from_prod_countable_left fun i =>
    hApp.measurable.comp (hInv.prodMk ((hMeas i).2.comp hy))
  have hTc : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hInner : Continuous (fun z : Amb n => innerSL ℝ z) :=
    (innerSL ℝ : Amb n →L[ℝ] Amb n →L[ℝ] ℝ).continuous
  have hRank : Continuous (fun z : Amb n => (innerSL ℝ z).smulRight z) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Amb n) (Amb n)).continuous.comp hInner).clm_apply continuous_id
  have hJ : Measurable J := by
    have h' : Measurable (fun z : K × I =>
        Geometry.tensorCoordinates ((innerSL ℝ (v z)).smulRight (v z))) :=
      (hTc.comp hRank).measurable.comp hv
    exact h'
  have hUnit (z : K × I) : ‖J z‖ = 1 := by
    have hν := ((hLaw (y z.1)).2.2.1 z.2).1
    have hv₁ : ‖v z‖ = 1 := by unfold v; rw [Unitary.norm_map,hν]
    have hSq := rank_one_hs_sq (v z) (v z)
    change ‖J z‖^2 = ‖v z‖^2*‖v z‖^2 at hSq
    rw [hv₁,one_pow,one_mul] at hSq
    nlinarith only [hSq,norm_nonneg (J z)]
  have hf₀ (z : K × I) : 0 ≤ f z :=
    mul_nonneg (hW _ (y z.1).property).1 ((hLaw (y z.1)).1 z.2)
  have hfB (z : K × I) : f z ≤ M := by
    have h₁ := Finset.single_le_sum (f := fun i => p (y z.1) i)
      (fun i _ => (hLaw (y z.1)).1 i) (Finset.mem_univ z.2)
    rw [(hLaw (y z.1)).2.1] at h₁
    exact (mul_le_mul (hW _ (y z.1).property).2 h₁ ((hLaw (y z.1)).1 z.2) hM).trans_eq (mul_one _)
  have hFin : IsFiniteMeasure ξ := finite_sample_density_isFiniteMeasure μ hfB
  let _ : IsFiniteMeasure ξ := hFin
  have hfI : Integrable f (μ.prod N) := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ z)]; exact hfB z)
  have hMass : ξ.real univ = centerNormalMass hn t w x := by
    have hf₁ : Integrable (fun z => f z • (1 : ℝ)) (μ.prod N) := by simpa using hfI
    have he := finite_sample_density_integral μ hf hf₀ hf₁
    change (∫ z, (1 : ℝ) ∂ξ) = ∫ g, ∑ i, f (g,i) • (1 : ℝ) ∂μ at he
    rw [integral_const,smul_eq_mul,mul_one] at he
    rw [he]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    simp only [smul_eq_mul,mul_one]
    change (∑ i, w (y g).val*p (y g) i) = w ((g : End n) x)
    rw [← Finset.mul_sum,(hLaw (y g)).2.1,mul_one]
  have hJfI : Integrable (fun z => f z • J z) (μ.prod N) :=
    Integrable.of_bound (hf.smul hJ).aestronglyMeasurable M
      (Eventually.of_forall fun z => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf₀ z),hUnit z,mul_one]
        exact hfB z)
  have hMoment : (∫ z, J z ∂ξ) = centerNormalMoment hn t w (complement A) x := by
    have he := finite_sample_density_integral μ hf hf₀ hJfI
    change (∫ z, J z ∂ξ) = _ at he
    rw [he]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    have hT := rotate_complement_normal_sum g x (p (y g)) (ν (y g)) (hLaw (y g)).2.2.2
    change (∑ i, (w (y g).val * p (y g) i) • J (g,i)) =
      w ((g : End n) x) • Geometry.tensorCoordinates (rotateTensor g (complement A) x)
    rw [hT,map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,smul_smul]
    rfl
  exact ⟨⟨ξ,hFin,J,hJ,Eventually.of_forall hUnit,hMass,hMoment⟩⟩

/-- The variance of the genuine transported line law is exactly the
exceptional-center quantity used in (P:25). -/
theorem actual_center_projection_variance (hn : 0 < n) {t : ℝ} {w : Amb n → ℝ} {x : Amb n}
    (C : CenterProjectionLaw hn t w A x) (hMass : 0 < centerNormalMass hn t w x) :
    let p := centerNormalMass hn t w x
    let N := centerNormalMoment hn t w (complement A) x
    ∫ z, ‖C.tensor z - p⁻¹ • N‖^2 ∂C.law = p - ‖N‖^2/p := by
  let _ : IsFiniteMeasure C.law := C.finite
  have hI : Integrable C.tensor C.law :=
    Integrable.of_bound C.measurable.aestronglyMeasurable 1 (C.unit.mono fun _ h => h.le)
  have hv := unnormalized_unit_variance C.law C.tensor hI C.unit (C.mass.symm ▸ hMass)
  rw [C.mass,C.firstMoment] at hv
  exact hv

/-- The sample mean has Hilbert norm at most one after mass
normalization, including the zero-mass convention. -/
theorem actual_center_projection_mean_norm (hn : 0 < n) {t : ℝ} {w : Amb n → ℝ} {x : Amb n}
    (C : CenterProjectionLaw hn t w A x) :
    ‖(centerNormalMass hn t w x)⁻¹ • centerNormalMoment hn t w (complement A) x‖ ≤ 1 := by
  let _ : IsFiniteMeasure C.law := C.finite
  let p := centerNormalMass hn t w x
  let N := centerNormalMoment hn t w (complement A) x
  have hnP : 0 ≤ p := by unfold p; rw [← C.mass]; exact ENNReal.toReal_nonneg
  have hBound : ‖N‖ ≤ p := by
    unfold N p
    rw [← C.firstMoment, ← C.mass]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [integral_congr_ae C.unit, integral_const, smul_eq_mul, mul_one]
  change ‖p⁻¹ • N‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hnP)]
  by_cases hp : p = 0
  · simp [hp]
  · exact (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hnP)).trans_eq (inv_mul_cancel₀ hp)

/-- The pointwise good-center replacement estimate for the actual
sampled and transported normal law in (P:25). -/
theorem actual_center_replace_projector_good (hn : 0 < n) {t : ℝ} {w : Amb n → ℝ} {x : Amb n}
    (C : CenterProjectionLaw hn t w A x) (hp : 0 < centerNormalMass hn t w x)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : RoundRotationGroup n × Fin (n+2) → H) (hV : MemLp V 2 C.law)
    (Y : H →L[ℝ] TensorCoordinates n) {a : ℝ}
    (ha : centerNormalMass hn t w x - ‖centerNormalMoment hn t w (complement A) x‖^2 /
      centerNormalMass hn t w x ≤ a) :
    let m := (centerNormalMass hn t w x)⁻¹ • centerNormalMoment hn t w (complement A) x
    |∫ z, ⟪Y (V z),C.tensor z-m⟫_ℝ ∂C.law|^2 ≤
      ‖Y‖^2 * (∫ z, ‖V z‖^2 ∂C.law) * a := by
  let _ : IsFiniteMeasure C.law := C.finite
  have hM : 0 < C.law.real univ := by rw [C.mass]; exact hp
  have hBound := conditional_projection_replace_sq C.law C.tensor C.measurable.aestronglyMeasurable
    C.unit hM V hV Y
  dsimp only at hBound
  rw [C.mass,C.firstMoment] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)))

end YauGap.Endpoint
