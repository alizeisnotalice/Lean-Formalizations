module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

def stopDerivative (a r : ℝ) : ℝ :=
  Real.smoothTransition ((2 * a - r) / a)

theorem stopDerivative_contDiff (a : ℝ) : ContDiff ℝ ∞ (stopDerivative a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a)

theorem stopDerivative_one {a r : ℝ} (ha : 0 < a) (hr : r ≤ a) :
    stopDerivative a r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ ha).2
  linarith

theorem stopDerivative_zero {a r : ℝ} (ha : 0 < a) (hr : 2 * a ≤ r) :
    stopDerivative a r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) ha.le)

theorem stopDerivative_nonneg (a r : ℝ) : 0 ≤ stopDerivative a r :=
  Real.smoothTransition.nonneg _

theorem stopDerivative_le_one (a r : ℝ) : stopDerivative a r ≤ 1 :=
  Real.smoothTransition.le_one _

def stoppedLength (a r : ℝ) : ℝ :=
  ∫ u in 0..r, stopDerivative a u

theorem hasDerivAt_stoppedLength (a r : ℝ) :
    HasDerivAt (stoppedLength a) (stopDerivative a r) r := by
  have hc := (stopDerivative_contDiff a).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem stoppedLength_contDiff (a : ℝ) : ContDiff ℝ ∞ (stoppedLength a) := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun r => (hasDerivAt_stoppedLength a r).differentiableAt, ?_⟩
  rw [show deriv (stoppedLength a) = stopDerivative a from
        funext fun r => (hasDerivAt_stoppedLength a r).deriv]
  exact stopDerivative_contDiff a

theorem stoppedLength_eq_self {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hra : r ≤ a) :
    stoppedLength a r = r := by
  unfold stoppedLength
  rw [intervalIntegral.integral_congr (g := fun _ => 1)]
  · simp
  · intro u hu
    rw [uIcc_of_le hr] at hu
    exact stopDerivative_one ha (hu.2.trans hra)

theorem stoppedLength_nonneg_le {a r : ℝ} (hr : 0 ≤ r) :
    0 ≤ stoppedLength a r ∧ stoppedLength a r ≤ r := by
  unfold stoppedLength
  have hi := (stopDerivative_contDiff a).continuous.intervalIntegrable (μ := volume) 0 r
  refine ⟨intervalIntegral.integral_nonneg hr (fun u _ => stopDerivative_nonneg a u), ?_⟩
  calc
    (∫ u in 0..r, stopDerivative a u) ≤ ∫ _ in 0..r, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hr hi intervalIntegrable_const
        (fun u _ => stopDerivative_le_one a u)
    _ = r := by simp

theorem stoppedLength_le_two_mul {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    stoppedLength a r ≤ 2 * a := by
  by_cases h : r ≤ 2 * a
  · exact (stoppedLength_nonneg_le hr).2.trans h
  have hir : 2 * a ≤ r := le_of_not_ge h
  have hc := (stopDerivative_contDiff a).continuous
  have htail : (∫ u in (2 * a)..r, stopDerivative a u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro u hu
      rw [uIcc_of_le hir] at hu
      exact stopDerivative_zero ha hu.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (2 * a)) (hc.intervalIntegrable (μ := volume) (2 * a) r)
  unfold stoppedLength
  rw [← hadd, htail, add_zero]
  exact (stoppedLength_nonneg_le (mul_nonneg (by norm_num) ha.le)).2

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The actual bounded radial test for the trace detector of §9.1. -/
def radialDetector (a : ℝ) (x : V) : V := (stoppedLength a ‖x‖ / ‖x‖) • x

theorem radialDetector_eq_self {a : ℝ} (ha : 0 < a) {x : V} (hx : ‖x‖ ≤ a) :
    radialDetector a x = x := by
  by_cases h : x = 0
  · simp [h, radialDetector]
  simp [radialDetector, stoppedLength_eq_self ha (norm_nonneg _) hx, norm_ne_zero_iff.mpr h]

theorem radialDetector_norm_le {a : ℝ} (ha : 0 < a) (x : V) :
    ‖radialDetector a x‖ ≤ 2 * a := by
  by_cases h : x = 0
  · simp [h, radialDetector, ha.le]
  simp only [radialDetector, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (stoppedLength_nonneg_le (norm_nonneg x)).1 (norm_nonneg x))]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  exact stoppedLength_le_two_mul ha (norm_nonneg x)

theorem radialDetector_contDiff {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (radialDetector a : V → V) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiff_id.contDiffAt : ContDiffAt ℝ ∞ (fun x : V => x) 0).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : V => a) 0) (by simpa using ha)] with z hz
    exact radialDetector_eq_self ha hz.le
  have hn : ContDiffAt ℝ ∞ (fun z : V => ‖z‖) x := contDiffAt_norm ℝ hx
  exact (((stoppedLength_contDiff a).contDiffAt.comp x hn).div hn
    (norm_ne_zero_iff.mpr hx)).smul contDiff_id.contDiffAt

theorem radialDetector_derivative_at_zero {a : ℝ} (ha : 0 < a) :
    fderiv ℝ (radialDetector a : V → V) 0 = ContinuousLinearMap.id ℝ V := by
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually_lt
    (continuousAt_const : ContinuousAt (fun _ : V => a) 0) (by simpa using ha)] with z hz
  exact radialDetector_eq_self ha hz.le

/-- The derivative replaces exactly one eigenvalue of a scalar
multiple of the identity. -/
theorem radialDetector_fderiv_nonzero (a : ℝ) {x : V} (hx : x ≠ 0) :
    fderiv ℝ (radialDetector a : V → V) x =
      (stoppedLength a ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ V +
      (stopDerivative a ‖x‖ - stoppedLength a ‖x‖ / ‖x‖) •
        InnerProductSpace.rankOne ℝ (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := by
  have hnorm := norm_ne_zero_iff.mpr hx
  have hn : HasFDerivAt (fun z : V => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero _ hnorm)
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hns
    convert hns using 1
    ext w
    simp
    field_simp
  have hRatio := (hasDerivAt_stoppedLength a ‖x‖).div (hasDerivAt_id ‖x‖) hnorm
  have hComp := hRatio.comp_hasFDerivAt x hn
  have hF := hComp.smul (hasFDerivAt_id x)
  change HasFDerivAt (radialDetector a) _ x at hF
  rw [hF.fderiv]
  ext w
  simp
  simp only [smul_smul]
  congr 1
  field_simp

theorem radialDetector_derivative_bounds {a : ℝ} (ha : 0 < a) (x y : V) :
    0 ≤ ⟪fderiv ℝ (radialDetector a) x y, y⟫_ℝ ∧
      ⟪fderiv ℝ (radialDetector a) x y, y⟫_ℝ ≤ ‖y‖ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    rw [radialDetector_derivative_at_zero ha]
    simp
  rw [radialDetector_fderiv_nonzero a hx]
  let u : V := ‖x‖⁻¹ • x
  let α : ℝ := stoppedLength a ‖x‖ / ‖x‖
  let β : ℝ := stopDerivative a ‖x‖
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, ne_of_gt hx']
  have hα : 0 ≤ α ∧ α ≤ 1 :=
    ⟨div_nonneg (stoppedLength_nonneg_le hx'.le).1 hx'.le,
      (div_le_one hx').2 (stoppedLength_nonneg_le hx'.le).2⟩
  have hβ : 0 ≤ β ∧ β ≤ 1 :=
    ⟨stopDerivative_nonneg a ‖x‖, stopDerivative_le_one a ‖x‖⟩
  have hproj : ⟪u, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hCS := abs_real_inner_le_norm u y
    rw [hu, one_mul] at hCS
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hCS _
  change 0 ≤ ⟪(α • ContinuousLinearMap.id ℝ V +
    (β - α) • InnerProductSpace.rankOne ℝ u u) y, y⟫_ℝ ∧ _
  have hPair :
      ⟪(α • ContinuousLinearMap.id ℝ V + (β - α) • InnerProductSpace.rankOne ℝ u u) y, y⟫_ℝ =
      α * (‖y‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2) + β * ⟪u, y⟫_ℝ ^ 2 := by
    simp [inner_add_left, real_inner_smul_left]
    ring
  change 0 ≤ ⟪(α • ContinuousLinearMap.id ℝ V +
    (β - α) • InnerProductSpace.rankOne ℝ u u) y, y⟫_ℝ ∧
    ⟪(α • ContinuousLinearMap.id ℝ V + (β - α) • InnerProductSpace.rankOne ℝ u u) y, y⟫_ℝ ≤ ‖y‖ ^ 2
  rw [hPair]
  constructor
  · exact add_nonneg (mul_nonneg hα.1 (sub_nonneg.mpr hproj)) (mul_nonneg hβ.1 (sq_nonneg _))
  · calc
      _ ≤ 1 * (‖y‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2) + 1 * ⟪u, y⟫_ℝ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hα.2 (sub_nonneg.mpr hproj))
          (mul_le_mul_of_nonneg_right hβ.2 (sq_nonneg _))
      _ = ‖y‖ ^ 2 := by ring

/-- No dimension factor appears in the trace of a product with the probe.
For a trace-free term the scalar part vanishes, leaving just the unit
rank-one evaluation. -/
theorem radialDetector_trace_free_bound [FiniteDimensional ℝ V]
    {a : ℝ} (ha : 0 < a) (x : V) (H : V →L[ℝ] V)
    (hTrace : LinearMap.trace ℝ V H.toLinearMap = 0) :
    |LinearMap.trace ℝ V ((fderiv ℝ (radialDetector a) x).comp H).toLinearMap| ≤ ‖H‖ := by
  by_cases hx : x = 0
  · subst x
    rw [radialDetector_derivative_at_zero ha]
    simp [hTrace]
  rw [radialDetector_fderiv_nonzero a hx]
  let u : V := ‖x‖⁻¹ • x
  let α : ℝ := stoppedLength a ‖x‖ / ‖x‖
  let β : ℝ := stopDerivative a ‖x‖
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ne_of_gt hx']
  have hα : 0 ≤ α ∧ α ≤ 1 :=
    ⟨div_nonneg (stoppedLength_nonneg_le hx'.le).1 hx'.le,
      (div_le_one hx').2 (stoppedLength_nonneg_le hx'.le).2⟩
  have hβ : 0 ≤ β ∧ β ≤ 1 :=
    ⟨stopDerivative_nonneg a ‖x‖, stopDerivative_le_one a ‖x‖⟩
  change |LinearMap.trace ℝ V
    ((α • ContinuousLinearMap.id ℝ V + (β - α) • InnerProductSpace.rankOne ℝ u u).comp H).toLinearMap| ≤ _
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, map_smul, hTrace, smul_zero, zero_add]
  have hRank : ((InnerProductSpace.rankOne ℝ u u).comp H).toLinearMap =
      ((innerSL ℝ u).comp H).toLinearMap.smulRight u := by
    ext y
    simp
  rw [hRank, LinearMap.trace_smulRight]
  change |(β - α) * ⟪u, H u⟫_ℝ| ≤ _
  rw [abs_mul]
  have hCoef : |β - α| ≤ 1 := abs_le.2 ⟨by linarith [hβ.1, hα.2], by linarith [hβ.2, hα.1]⟩
  calc
    _ ≤ 1 * (‖u‖ * ‖H u‖) :=
      mul_le_mul hCoef (abs_real_inner_le_norm u (H u)) (abs_nonneg _) zero_le_one
    _ ≤ ‖H‖ := by
      have hOp := H.le_opNorm u
      simpa [hu] using hOp

theorem radialDetector_fderiv_eq_id {a : ℝ} (ha : 0 < a) (x : V) (hx : ‖x‖ ≤ a) :
    fderiv ℝ (radialDetector a) x = ContinuousLinearMap.id ℝ V := by
  by_cases hx' : x = 0
  · simpa [hx'] using radialDetector_derivative_at_zero (V := V) ha
  rw [radialDetector_fderiv_nonzero a hx', stoppedLength_eq_self ha (norm_nonneg _) hx,
    stopDerivative_one ha hx, div_self (norm_ne_zero_iff.mpr hx')]
  simp

/-- Contribution of one sampled rank-one normal to the trace detector.
The weight ψ is retained pointwise, and the trace equals ψ on the
specified small-gradient region including its boundary. -/
theorem radialDetector_sampled_normal [FiniteDimensional ℝ V]
    {a : ℝ} (ha : 0 < a) (x ν : V) (hν : ‖ν‖ = 1) (ψ : ℝ) (hψ : 0 ≤ ψ ∧ ψ ≤ 1) :
    let signal := ψ * LinearMap.trace ℝ V
      ((fderiv ℝ (radialDetector a) x).comp (InnerProductSpace.rankOne ℝ ν ν)).toLinearMap
    0 ≤ signal ∧ signal ≤ 1 ∧ (‖x‖ ≤ a → signal = ψ) := by
  let D := fderiv ℝ (radialDetector a) x
  have hrank : (D.comp (InnerProductSpace.rankOne ℝ ν ν)).toLinearMap =
      (innerSL ℝ ν).toLinearMap.smulRight (D ν) := by
    ext y
    simp
  have htrace : LinearMap.trace ℝ V (D.comp (InnerProductSpace.rankOne ℝ ν ν)).toLinearMap =
      ⟪D ν, ν⟫_ℝ := by
    rw [hrank, LinearMap.trace_smulRight]
    exact real_inner_comm (D ν) ν
  let signal := ψ * LinearMap.trace ℝ V (D.comp (InnerProductSpace.rankOne ℝ ν ν)).toLinearMap
  change 0 ≤ signal ∧ signal ≤ 1 ∧ (‖x‖ ≤ a → signal = ψ)
  rw [show signal = ψ * ⟪D ν, ν⟫_ℝ by
    change ψ * LinearMap.trace ℝ V (D.comp (InnerProductSpace.rankOne ℝ ν ν)).toLinearMap = _
    rw [htrace]]
  have hBounds := radialDetector_derivative_bounds ha x ν
  rw [hν, one_pow] at hBounds
  refine ⟨mul_nonneg hψ.1 hBounds.1, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hBounds.2 hψ.1).trans (by simpa using hψ.2)
  · intro hx
    have hid : D = ContinuousLinearMap.id ℝ V := radialDetector_fderiv_eq_id ha x hx
    rw [hid, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, hν]
    ring

end

end YauGap.Recovery
