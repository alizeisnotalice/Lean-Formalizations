module

public import Gap.Geometry.Dilation
public import Gap.Geometry.FirstVariation
public import Gap.Geometry.Embedded
public import YauGap.FirstEigenvalue

/-! # Reduction of the hypersurface inequality to the stationary stress inequality -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Pointwise Topology

namespace YauGap.Geometry

variable {n : ℕ} {M : Set (Amb n)}

def dilatedTangent (r : ℝ) (M : Set (Amb n)) (y : Amb n) : End n :=
  surfaceTangent M (r⁻¹ • y)

private theorem normalizedArea_ne_zero (hM : Hypersurface M) :
    embeddedArea n M univ ≠ 0 := (surfaceMeasure_pos hM).ne'

private theorem normalizedArea_finite (hM : Hypersurface M) :
    embeddedArea n M univ ≠ (⊤ : ℝ≥0∞) :=
  (surfaceMeasure_finite hM.1 hM.2.2.2.1).measure_univ_lt_top.ne

private theorem ae_mem_normalizedArea (hM : Hypersurface M) :
    ∀ᵐ x ∂normalizedArea n M, x ∈ M :=
  Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) ((embeddedArea n M univ)⁻¹)

private theorem dilation_smooth (r : ℝ) : ContDiff ℝ ∞ (fun x : Amb n => r • x) :=
  contDiff_id.const_smul r

private theorem trace_dilation (r : ℝ) (hr : r ≠ 0)
    (Y : Amb n → Amb n) (x : Amb n) :
    stressDivTest (dilatedTangent r M) Y (r • x) =
      r⁻¹ * stressDivTest (surfaceTangent M) (fun z => Y (r • z)) x := by
  have htrace :
      stressDivTest (surfaceTangent M) (fun z => Y (r • z)) x =
        r * stressDivTest (dilatedTangent r M) Y (r • x) := by
    simp only [stressDivTest, dilatedTangent, inv_smul_smul₀ hr, fderiv_comp_smul,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul,
      smul_eq_mul]
  rw [htrace, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- Normalized area on the actual dilated hypersurface, carrying its tangent
projection, is a stationary probability stress at radius (sqrt n). -/
theorem hypersurface_isStress (hM : Hypersurface M) (hn : 0 < n) :
    IsStress (normalizedArea n ((Real.sqrt (n : ℝ)) • M))
      (dilatedTangent (Real.sqrt (n : ℝ)) M) := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  let e := (Homeomorph.smulOfNeZero r hr.ne' : Amb n ≃ₜ Amb n).toMeasurableEquiv
  have hmp : Measure.map e (normalizedArea n M) = normalizedArea n (r • M) :=
    map_normalizedArea_dilation n hM.1.measurableSet hr.ne'
  let : IsProbabilityMeasure (normalizedArea n M) :=
    isProbabilityMeasure_normalizedArea (normalizedArea_ne_zero hM) (normalizedArea_finite hM)
  have hMr : IsCompact (r • M) := hM.1.image (dilation_smooth r).continuous
  have hspan : ∀ᵐ x ∂normalizedArea n (r • M), x ∈ r • M :=
    Measure.ae_smul_measure (ae_restrict_mem hMr.measurableSet) ((embeddedArea n (r • M) univ)⁻¹)
  refine ⟨hmp ▸ inferInstanceAs (IsProbabilityMeasure (Measure.map e (normalizedArea n M))), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hspan] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hM.2.2.1 x hx, r]
  · have hcont : ContinuousOn (dilatedTangent r M) (r • M) := by
      refine (continuousOn_surfaceTangent hM).comp (dilation_smooth r⁻¹).continuous.continuousOn ?_
      rintro y ⟨x, hx, rfl⟩
      simpa only [inv_smul_smul₀ hr.ne'] using hx
    have hmeas := aemeasurable_restrict_of_measurable_subtype
      (μ := (μHE[n] : Measure (Amb n))) hMr.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    exact (hmeas.smul_measure ((embeddedArea n (r • M) univ)⁻¹)).aestronglyMeasurable
  · filter_upwards [hspan] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h := surfaceTangent_admissible_unit hM hx
    change Admissible (r • x) (surfaceTangent M (r⁻¹ • (r • x)))
    rw [inv_smul_smul₀ hr.ne']
    refine ⟨?_, h.2⟩
    simp [h.1]
  · intro Y hY hTang
    rw [← hmp, e.measurableEmbedding.integral_map]
    change (∫ x, stressDivTest (dilatedTangent r M) Y (r • x) ∂normalizedArea n M) = 0
    simp_rw [trace_dilation r hr.ne', integral_const_mul]
    have hYd : ContDiff ℝ ∞ (fun x => Y (r • x)) := hY.comp (dilation_smooth r)
    have hRad : (∫ x, ⟪Y (r • x), x⟫_ℝ ∂surfaceMeasure M) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem hM.1.measurableSet] with x hx
      have hnrm : ‖r • x‖ = Real.sqrt (n : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hM.2.2.1 x hx, mul_one]
      have h := hTang (r • x) hnrm
      rw [real_inner_smul_right] at h
      exact (mul_eq_zero.mp h).resolve_left hr.ne'
    rw [normalizedArea, integral_smul_measure]
    change r⁻¹ * (((embeddedArea n M univ)⁻¹).toReal •
      ∫ x, stressDivTest (surfaceTangent M) (fun z => Y (r • z)) x ∂surfaceMeasure M) = 0
    rw [unit_first_variation hM hYd, hRad]
    simp

private theorem scalar_normalization_pos (hM : Hypersurface M) :
    0 < ((embeddedArea n M univ)⁻¹).toReal := by
  apply ENNReal.toReal_pos
  · exact ENNReal.inv_ne_zero.mpr (normalizedArea_finite hM)
  · exact ENNReal.inv_ne_top.mpr (normalizedArea_ne_zero hM)

private theorem projection_energy_density (hM : Hypersurface M) {x : Amb n} (hx : x ∈ M)
    (f : Amb n → ℝ) :
    ⟪surfaceTangent M x (gradient f x), gradient f x⟫_ℝ =
      ‖surfaceGradient M f x‖ ^ 2 := by
  obtain ⟨U, X, hPatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  rw [surfaceGradient, surfaceTangent_eq_chart hPatch hu]
  change ⟪(LinearMap.range (fderiv ℝ X u).toLinearMap).starProjection _, _⟫_ℝ = _
  rw [inner_project_left, real_inner_self_eq_norm_sq]
  rfl

/-- A smooth stationary stress bound implies the classical eigenvalue bound
for every hypersurface, with exactly the same (c). -/
theorem hypersurface_bound_of_smoothBound {c : ℝ} (h : SmoothBound c) (hn : 2 ≤ n)
    (hM : Hypersurface M) :
    ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ ((1 / 2 : ℝ) + c) * (n : ℝ) ≤ l := by
  have hn0 : 0 < n := by omega
  let r := Real.sqrt (n : ℝ)
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hr : 0 < r := Real.sqrt_pos.2 hnreal
  let e := (Homeomorph.smulOfNeZero r hr.ne' : Amb n ≃ₜ Amb n).toMeasurableEquiv
  let τ := normalizedArea n (r • M)
  have hτ : Measure.map e (normalizedArea n M) = τ :=
    map_normalizedArea_dilation n hM.1.measurableSet hr.ne'
  let l := firstRayleighValue M
  have hl := firstRayleighValue_isLeast hM hn0
  obtain ⟨f, hf, hvalue⟩ := firstRayleighValue_attained hM hn0
  let F := fun y : Amb n => f (r⁻¹ • y)
  have hF : ContDiff ℝ ∞ F := hf.1.comp (dilation_smooth r⁻¹)
  have hh := h n hn τ (dilatedTangent r M) (hypersurface_isStress hM hn0) F hF
  have hcenter : ∫ y, F y ∂τ = 0 := by
    rw [← hτ, e.measurableEmbedding.integral_map]
    change (∫ x, f (r⁻¹ • (r • x)) ∂normalizedArea n M) = 0
    simp only [inv_smul_smul₀ hr.ne']
    rw [normalizedArea, integral_smul_measure]
    change _ * (∫ x, f x ∂surfaceMeasure M) = 0
    rw [hf.2.1, mul_zero]
  let a := ((embeddedArea n M univ)⁻¹).toReal
  have ha : 0 < a := scalar_normalization_pos hM
  have hvar : variance τ F = a * surfaceMass M f := by
    rw [variance, hcenter, ← hτ, e.measurableEmbedding.integral_map]
    change (∫ x, (f (r⁻¹ • (r • x)) - 0) ^ 2 ∂normalizedArea n M) = _
    simp only [sub_zero, inv_smul_smul₀ hr.ne']
    rw [normalizedArea, integral_smul_measure]
    rfl
  have henergy : energy τ (dilatedTangent r M) F =
      (n : ℝ)⁻¹ * (a * dirichletEnergy M f) := by
    rw [energy, ← hτ, e.measurableEmbedding.integral_map]
    change (∫ x, ⟪dilatedTangent r M (r • x) (gradient F (r • x)),
                    gradient F (r • x)⟫_ℝ ∂normalizedArea n M) = _
    have hsquare : r ^ 2 = n := Real.sq_sqrt (le_of_lt hnreal)
    have hd : (fun x => ⟪dilatedTangent r M (r • x) (gradient F (r • x)),
          gradient F (r • x)⟫_ℝ) =ᵐ[normalizedArea n M]
        fun x => (n : ℝ)⁻¹ * ‖surfaceGradient M f x‖ ^ 2 := by
      filter_upwards [ae_mem_normalizedArea hM] with x hx
      simp only [dilatedTangent, inv_smul_smul₀ hr.ne', F]
      rw [real_inner_comm, energy_dilated_test r hr.ne', hsquare, real_inner_comm,
        projection_energy_density hM hx]
    rw [integral_congr_ae hd, integral_const_mul, normalizedArea, integral_smul_measure]
    rfl
  rw [hvar, henergy] at hh
  refine ⟨l, hl, ?_⟩
  have hmass : 0 < surfaceMass M f := hf.2.2
  have hd : ((1 / 2 : ℝ) + c) * (n : ℝ) * surfaceMass M f ≤ dirichletEnergy M f := by
    have hscale := mul_le_mul_of_nonneg_left hh hnreal.le
    rw [← mul_assoc (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hnreal.ne', one_mul] at hscale
    apply (mul_le_mul_iff_of_pos_left ha).mp
    convert hscale using 1 <;> ring
  dsimp only [l]
  rw [← hvalue, rayleighQuotient, le_div_iff₀ hmass]
  exact hd

theorem hypersurfaceGap_of_stressGap
    (h : ∃ c : ℝ, 0 < c ∧ SmoothBound c) : HypersurfaceGap := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, fun _ hn _ hM => hypersurface_bound_of_smoothBound h hn hM⟩

end YauGap.Geometry
