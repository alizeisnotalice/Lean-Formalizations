module

public import Gap.Moving.RoundLoad
public import Gap.Moving.RoundGraphEstimate
public import Gap.Core.RoundVolume
public import YauGap.Extension.EquatorIntegral
public import YauGap.Rellich.Compact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Rellich compactness for the actual rescaled round graph -/

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving YauGap.Harmonic YauGap.Extension YauGap.Limit YauGap.Hodge YauGap.Geometry

variable {n : ℕ}

theorem lp_norm_sq_eq_of_ae
    {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} (u : Lp V 2 μ) (f : Ω → V) (h : u =ᵐ[μ] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.mono fun x hx => by
    change ⟪u x,u x⟫_ℝ = ‖f x‖^2
    rw [real_inner_self_eq_norm_sq, hx])

private theorem round_smooth_mass (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖roundH2Value (smoothRoundH2 (round n) (round_support n) f hf)‖^2 =
      ∫ x, (f x)^2 ∂round n := by
  have h : roundH2Value (smoothRoundH2 (round n) (round_support n) f hf) =ᵐ[round n] f :=
    (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
  simpa only [Real.norm_eq_abs, sq_abs] using lp_norm_sq_eq_of_ae _ f h

private theorem round_smooth_grad_mass (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖(smoothRoundH2 (round n) (round_support n) f hf).val.2.1‖^2 =
      ∫ x, ‖gradS f x‖^2 ∂round n := by
  exact lp_norm_sq_eq_of_ae _ _
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hf).continuous).coeFn_toLp

private theorem pull_dilated_sphere_measure (hn : 0 < n) :
    MeasurePreserving (fun x : Amb n => (Real.sqrt n)⁻¹ • x) (round n)
      (((sphereVolume n) univ)⁻¹ • sphereVolume n) := by
  let r := Real.sqrt n
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have h₁ : Measurable (fun x : Amb n => r • x) := by fun_prop
  have h₂ : Measurable (fun x : Amb n => r⁻¹ • x) := by fun_prop
  refine ⟨h₂, ?_⟩
  rw [round_eq_map_sphereVolume, Measure.map_map h₂ h₁]
  rw [show (fun x : Amb n => r⁻¹ • x) ∘ (fun x : Amb n => r • x) = id by
    funext x
    exact inv_smul_smul₀ hr x]
  exact Measure.map_id

/-- Exact value and gradient norm scaling to the unit sphere. -/
theorem scaled_test_integrals (hn : 0 < n) (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    let g (x : Amb n) := f (Real.sqrt n • x)
    (∫ x, (g x)^2 ∂sphereVolume n) =
      (sphereVolume n).real univ * (∫ x, (f x)^2 ∂round n) ∧
    (∫ x, ‖roundGradient g x‖^2 ∂sphereVolume n) =
      (n : ℝ) * (sphereVolume n).real univ * (∫ x, ‖gradS f x‖^2 ∂round n) := by
  let M := (sphereVolume n).real univ
  have hM : 0 < M := sphereVolume_mass_pos n
  have hGrad := YauGap.integral_round n (fun x => ‖gradS f x‖^2) ((contDiff_roundGrad hf).continuous.norm.pow 2)
  have hMass := YauGap.integral_round n (fun x => (f x)^2) (hf.continuous.pow 2)
  constructor
  · change (∫ x, (f (Real.sqrt n • x))^2 ∂sphereVolume n) = M * _
    rw [hMass]
    change _ = M * (M⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  · change (∫ x, ‖roundGradient (fun y => f (Real.sqrt n • y)) x‖^2 ∂sphereVolume n) = _
    rw [← unitGrad_eq_roundGradient, unitGrad_dilation hn f]
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity), integral_const_mul]
    rw [hGrad]
    change _ = (n : ℝ) * M * (M⁻¹ * _)
    rw [mul_assoc (n : ℝ), ← mul_assoc M, mul_inv_cancel₀ hM.ne', one_mul]

/-- The value component of the actual round second-order Sobolev graph
is a compact operator. The fixed-dimensional compact set comes from
Rellich on the literal equator, with exact measure and scale transport. -/
theorem compact_roundH2Value (hn : 0 < n) :
    IsCompactOperator (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n)) := by
  obtain ⟨embed, hEmbed⟩ := exists_equator_isometry n
  let M := equator (n+1)
  let hHyp := hypersurface_equator (n+1) (Nat.succ_pos n)
  let κ := sphereVolume n
  let ν := (κ univ)⁻¹ • κ
  let m := κ.real univ
  have hkPos : 0 < m := sphereVolume_mass_pos n
  have hkFinite : IsFiniteMeasure κ := finite_sphereVolume n
  have hTop : (κ univ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hkPos).1.ne'
  have hEmbedMeasure : MeasurePreserving embed κ (surfaceMeasure M) :=
    ⟨embed.continuous.measurable, map_sphereVolume hEmbed⟩
  let toUnit := Lp.compMeasurePreserving (E := ℝ) (p := 2) embed hEmbedMeasure
  let normUnit : Lp ℝ 2 κ →L[ℝ] Lp ℝ 2 ν :=
    Lp.LpToLpOfMeasureLeSMul hTop (le_rfl : ν ≤ (κ univ)⁻¹ • κ)
  let hDilate := pull_dilated_sphere_measure hn
  let toRound := Lp.compMeasurePreserving (E := ℝ) (p := 2)
    (fun x : Amb n => (Real.sqrt n)⁻¹ • x) hDilate
  let convert (u : Lp ℝ 2 (surfaceMeasure M)) := toRound (normUnit (toUnit u))
  have hContinuous : Continuous convert :=
    (Lp.isometry_compMeasurePreserving hDilate).continuous.comp
      (normUnit.continuous.comp (Lp.isometry_compMeasurePreserving hEmbedMeasure).continuous)
  let B := Rellich.boundedRestrictions hHyp (4*m) (4*(n : ℝ)*m)
  let K := convert '' closure B
  have hK : IsCompact K :=
    (Rellich.compact_closure_restrictions hHyp (4*m) (4*(n : ℝ)*m)).image hContinuous
  apply (isCompactOperator_iff_image_closedBall_subset_compact _ zero_lt_one).2
  refine ⟨K, hK, ?_⟩
  have hSmooth (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f)
      (hNorm : ‖smoothRoundH2 (round n) (round_support n) f hf‖ ≤ 2) :
      roundH2Value (smoothRoundH2 (round n) (round_support n) f hf) ∈ K := by
    let u := smoothRoundH2 (round n) (round_support n) f hf
    let g (x : Amb n) := f (Real.sqrt n • x)
    let F := roundLift embed g
    have hg : ContDiff ℝ ∞ g :=
      hf.comp (Real.sqrt n • ContinuousLinearMap.id ℝ (Amb n)).contDiff
    have hF : ContDiff ℝ ∞ F := smooth_roundLift embed hg
    let U := surfaceL2 hHyp F hF.continuous
    have hVNorm : ‖roundH2Value u‖ ≤ 2 := (le_max_left _ _).trans hNorm
    have hGradNorm : ‖u.val.2.1‖ ≤ 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hNorm
    have hV : (∫ x, (f x)^2 ∂round n) ≤ 4 := by
      rw [← round_smooth_mass f hf]
      nlinarith only [hVNorm, norm_nonneg (roundH2Value u)]
    have hD : (∫ x, ‖gradS f x‖^2 ∂round n) ≤ 4 := by
      rw [← round_smooth_grad_mass f hf]
      nlinarith only [hGradNorm, norm_nonneg u.val.2.1]
    obtain ⟨hmass, henergy⟩ := scaled_test_integrals hn f hf
    have hSurfaceMass : surfaceMass M F ≤ 4*m := by
      rw [equator_mass hEmbed]
      simp only [F, roundLift_apply]
      rw [hmass]
      exact (mul_le_mul_of_nonneg_left hV hkPos.le).trans_eq (mul_comm _ _)
    have hSurfaceEnergy : dirichletEnergy M F ≤ 4*(n : ℝ)*m := by
      rw [equator_energy hEmbed hF]
      simp only [F, roundLift_comp]
      rw [henergy]
      exact (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (n : ℝ)*m)).trans_eq
        (by ring)
    have hMem : U ∈ B := ⟨F, hF, rfl, hSurfaceMass, hSurfaceEnergy⟩
    have hUnit : toUnit U =ᵐ[κ] g := by
      have hU := hEmbedMeasure.quasiMeasurePreserving.ae_eq_comp (surfaceL2_ae hHyp F hF.continuous)
      filter_upwards [Lp.coeFn_compMeasurePreserving U hEmbedMeasure, hU] with x hx hx'
      change toUnit U x = g x
      rw [hx]
      exact hx'.trans (roundLift_apply embed g x)
    have hNormalized : normUnit (toUnit U) =ᵐ[ν] g :=
      (Lp.coeFn_LpToLpOfMeasureLeSMul hTop le_rfl (toUnit U)).trans (ae_smul_measure hUnit _)
    have hRound : convert U =ᵐ[round n] f := by
      have hPull := hDilate.quasiMeasurePreserving.ae_eq_comp hNormalized
      filter_upwards [Lp.coeFn_compMeasurePreserving (normUnit (toUnit U)) hDilate, hPull]
        with x hx hx'
      change convert U x = f x
      rw [hx, hx']
      change f (Real.sqrt n • (Real.sqrt n)⁻¹ • x) = f x
      rw [smul_inv_smul₀ ((Real.sqrt_pos.2 (by exact_mod_cast hn)).ne') x]
    have hu : roundH2Value u =ᵐ[round n] f :=
      (memLp_roundSupport (round_support n) hf.continuous).coeFn_toLp
    exact ⟨U, subset_closure hMem, Lp.ext (hRound.trans hu.symm)⟩
  rintro _ ⟨u, hu, rfl⟩
  have huNorm : ‖u‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu
  let S : Set (RoundDomain n) :=
    {p | ∃ f : Amb n → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      p = smoothRoundH2 (round n) (round_support n) f hf ∧ ‖p‖ ≤ 2}
  have hS : u ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, ⟨f, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp
      (smoothRoundH2_denseRange (round_support n) u) (min ε 1) (lt_min hε zero_lt_one)
    have hpNorm : ‖smoothRoundH2 (round n) (round_support n) f.val f.property‖ ≤ 2 := by
      have hp₀ := hp.le.trans (min_le_right ε 1)
      calc
        _ ≤ ‖smoothRoundH2 (round n) (round_support n) f.val f.property-u‖ + ‖u‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (smoothRoundH2 (round n) (round_support n) f.val f.property-u) u
        _ ≤ 2 := by rw [← dist_eq_norm, dist_comm]; linarith only [hp₀, huNorm]
    exact ⟨_, ⟨f.val, f.property, rfl, hpNorm⟩, hp.trans_le (min_le_left _ _)⟩
  have hClosed : IsClosed (roundH2Value ⁻¹' K : Set (RoundDomain n)) :=
    hK.isClosed.preimage roundH2Value.continuous
  apply (closure_minimal ?_ hClosed) hS
  rintro p ⟨f, hf, rfl, hp⟩
  exact hSmooth f hf hp

end YauGap.Selection
