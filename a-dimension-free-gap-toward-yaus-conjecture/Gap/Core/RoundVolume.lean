module

public import Gap.Core.Round
public import YauGap.Limit.PoissonJet
public import YauGap.Rotation.ExponentialTangentOrbit
public import YauGap.Geometry.ReillyHarmonicField

/-! # Identifying angular probability with normalized induced area -/

@[expose] public noncomputable section

open Set MeasureTheory MeasureTheory.Measure Metric TopologicalSpace
open scoped ENNReal MeasureTheory InnerProductSpace

namespace YauGap

open Harmonic Rotation

variable {n : ℕ}

/-- The compact orthogonal group, realized as the stabilizer of zero. -/
abbrev Orth (n : ℕ) := orthogonalStabilizer (0 : Amb n)

/-- Normalized Haar measure on the stabilizer of x. -/
def stabilizerLaw (x : Amb n) : Measure (orthogonalStabilizer x) :=
  haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts (orthogonalStabilizer x))

instance stabilizerLaw_haar (x : Amb n) : IsHaarMeasure (stabilizerLaw x) := by
  unfold stabilizerLaw
  infer_instance

instance stabilizerLaw_prob (x : Amb n) : IsProbabilityMeasure (stabilizerLaw x) := by
  let K : PositiveCompacts (orthogonalStabilizer x) := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  constructor
  exact haarMeasure_self (K₀ := K)

instance stabilizerLaw_right (x : Amb n) : IsMulRightInvariant (stabilizerLaw x) :=
  orthogonalStabilizer_haar_rightInvariant x _

/-- Ambient action as a linear isometric equivalence. -/
def act (U : Orth n) : Amb n ≃ₗᵢ[ℝ] Amb n := Unitary.linearIsometryEquiv U.val

theorem continuous_act : Continuous (fun p : Orth n × Amb n => act p.1 p.2) :=
  ((isometry_stabilizerValue (0 : Amb n)).continuous.comp continuous_fst).clm_apply continuous_snd

theorem sphereVolume_preserving (e : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving e (sphereVolume n) (sphereVolume n) := by
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, sphereVolume, Absorption.sphereMeasure,
    Measure.restrict_apply (e.continuous.measurable hs), Measure.restrict_apply hs]
  have he : (e : Amb n → Amb n) ⁻¹' {x | ‖x‖ = 1} = {x | ‖x‖ = 1} := by
    ext; simp
  conv_lhs => rw [← he, ← preimage_inter]
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, smul_apply,
    e.isometry.hausdorffMeasure_preimage (Or.inr e.surjective), Set.range_eq_univ.mpr e.surjective, inter_univ]

theorem orth_unit_witness (x : Amb n) (hx : ‖x‖ = 1) :
    ∃ w : Amb n, ‖w‖ = 1 ∧ ⟪x, w⟫_ℝ = 0 := by
  obtain ⟨e,he⟩ := Geometry.exists_position_orthonormalFrame hx
  change Orthonormal ℝ (Matrix.vecCons x e) at he
  obtain ⟨_,ho,hu⟩ := orthonormal_vecCons_iff.mp he
  exact ⟨e 0, hu.norm_eq_one 0, ho 0⟩

theorem haar_orbit (x : Amb n) (hx : ‖x‖ = 1) :
    (stabilizerLaw (0 : Amb n)).map (fun U => act U x) =
      (sphericalProbability (Amb n)).map Subtype.val := by
  let y : sphere (0 : Amb n) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  obtain ⟨w,hw,hwx⟩ := orth_unit_witness x hx
  rw [← rotationEvaluation_haar_map y hw hwx (μ := stabilizerLaw (0 : Amb n)),
    Measure.map_map measurable_subtypeVal (measurable_rotationEvaluation y)]
  rfl

/-- Characterization by invariance, with support as an almost-everywhere condition. -/
theorem unit_law_unique (ν : Measure (Amb n)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hi : ∀ U : Orth n, MeasurePreserving (act U) ν ν) :
    ν = (sphericalProbability (Amb n)).map Subtype.val := by
  let μ := stabilizerLaw (0 : Amb n)
  let η := (sphericalProbability (Amb n)).map Subtype.val
  apply Measure.ext_of_lintegral
  intro f hf
  have h1 (U : Orth n) : (∫⁻ x, f (act U x) ∂ν) = ∫⁻ x, f x ∂ν :=
    (hi U).lintegral_comp hf
  have h2 : ∀ᵐ x ∂ν, (∫⁻ U, f (act U x) ∂μ) = ∫⁻ z, f z ∂η := by
    filter_upwards [hs] with x hx
    have hm : Measurable (fun U : Orth n => act U x) :=
      (continuous_act.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_map hf hm, show μ.map (fun U => act U x) = η from haar_orbit x hx]
  calc
    (∫⁻ x, f x ∂ν) = ∫⁻ U, ∫⁻ x, f (act U x) ∂ν ∂μ := by
      simp only [h1, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ U, f (act U x) ∂μ ∂ν :=
      lintegral_lintegral_swap (hf.comp continuous_act.measurable).aemeasurable
    _ = ∫⁻ x, (∫⁻ z, f z ∂η) ∂ν := lintegral_congr_ae h2
    _ = ∫⁻ z, f z ∂η := by rw [lintegral_const, measure_univ, mul_one]

theorem round_eq_map_sphereVolume (n : ℕ) :
    round n = Measure.map (fun x : Amb n => Real.sqrt n • x)
      (((sphereVolume n) univ)⁻¹ • sphereVolume n) := by
  let ν := ((sphereVolume n) univ)⁻¹ • sphereVolume n
  have : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have hp : (sphereVolume n) univ ≠ 0 := by
    exact (ENNReal.toReal_pos_iff.mp (Limit.sphereVolume_mass_pos n)).1.ne'
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]
  have hs : ∀ᵐ x ∂ν, ‖x‖ = 1 := by
    exact ae_smul_measure (ae_restrict_mem (measurableSet_eq_fun measurable_norm measurable_const)) _
  have hi (U : Orth n) : MeasurePreserving (act U) ν ν := by
    have he := sphereVolume_preserving (act U)
    refine ⟨he.measurable, ?_⟩
    exact (Measure.map_smul _ he.measurable.aemeasurable).trans (congrArg (_ • ·) he.map_eq)
  have hm : Measurable (fun x : Amb n => Real.sqrt n • x) :=
    by fun_prop
  change round n = Measure.map (fun x : Amb n => Real.sqrt n • x) ν
  rw [unit_law_unique ν hs hi, Measure.map_map hm measurable_subtypeVal]
  rfl

theorem integral_round (n : ℕ) (f : Amb n → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂round n) = ((sphereVolume n).real univ)⁻¹ *
      ∫ x, f (Real.sqrt n • x) ∂sphereVolume n := by
  have hm : Measurable (fun x : Amb n => Real.sqrt n • x) := by fun_prop
  rw [round_eq_map_sphereVolume, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

end YauGap
