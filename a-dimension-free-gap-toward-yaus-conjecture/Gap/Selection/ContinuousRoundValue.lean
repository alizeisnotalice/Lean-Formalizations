module

public import Gap.Moving.RoundInverse
public import Gap.Selection.UniformRoundResolvent
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

def unitBasePoint (n : ℕ) : RoundSphere n :=
  ⟨EuclideanSpace.basisFun (Fin (n+2)) ℝ 0, by
    simp only [mem_sphere, dist_zero_right, OrthonormalBasis.norm_eq_one]⟩

/-- Extend the inverse radial dilation measurably off the carrying sphere. -/
def roundUnitPoint (hn : 0 < n) (x : Amb n) : RoundSphere n := by
  classical
  exact ⟨if ‖x‖ = Real.sqrt n then (Real.sqrt n)⁻¹ • x else (unitBasePoint n).val, by
    rw [mem_sphere, dist_zero_right]
    split_ifs with hx
    · have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
    · simpa using (unitBasePoint n).property⟩

theorem roundUnitPoint_on_sphere (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (roundUnitPoint hn x).val = (Real.sqrt n)⁻¹ • x := by
  classical
  simp [roundUnitPoint, hx]

theorem measurable_roundUnitPoint (hn : 0 < n) : Measurable (roundUnitPoint hn) := by
  classical
  apply Measurable.subtype_mk
  exact ((measurable_const (a := (Real.sqrt n)⁻¹)).smul measurable_id).ite
    (measurableSet_eq_fun measurable_norm measurable_const) measurable_const

def roundUnitMeasure (hn : 0 < n) : Measure (RoundSphere n) :=
  (round n).map (roundUnitPoint hn)

instance roundUnitMeasure_probability (hn : 0 < n) : IsProbabilityMeasure (roundUnitMeasure hn) :=
  ⟨by rw [roundUnitMeasure, Measure.map_apply (measurable_roundUnitPoint hn) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem mp_roundUnitPoint (hn : 0 < n) :
    MeasurePreserving (roundUnitPoint hn) (round n) (roundUnitMeasure hn) :=
  ⟨measurable_roundUnitPoint hn, rfl⟩

/-- A continuous function on the unit sphere, evaluated in physical round L²
after undoing the dilation. -/
def continuousRoundValue (hn : 0 < n) : C(RoundSphere n, ℝ) →L[ℝ] Lp ℝ 2 (round n) :=
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (𝕜 := ℝ) (p := 2) _ (mp_roundUnitPoint hn)).toContinuousLinearMap).comp
    (ContinuousMap.toLp 2 (roundUnitMeasure hn) ℝ)

theorem continuousRoundValue_ae (hn : 0 < n) (f : C(RoundSphere n, ℝ)) :
    continuousRoundValue hn f =ᵐ[round n] f ∘ roundUnitPoint hn := by
  have h₁ := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (roundUnitMeasure hn) ℝ f)
    (mp_roundUnitPoint hn)
  have h₂ := (mp_roundUnitPoint hn).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (roundUnitMeasure hn) f)
  exact h₁.trans h₂

def physicalSmoothTest (n : ℕ) (f : SmoothSphereTests n) : Amb n → ℝ :=
  fun x => f.val ((Real.sqrt n)⁻¹ • x)

theorem smooth_physicalSmoothTest (n : ℕ) (f : SmoothSphereTests n) :
    ContDiff ℝ ∞ (physicalSmoothTest n f) :=
  (SmoothSphereTests.smooth f).comp
    ((Real.sqrt n)⁻¹ • ContinuousLinearMap.id ℝ (Amb n)).contDiff

theorem continuousRoundValue_smoothRestrict (hn : 0 < n) (f : SmoothSphereTests n) :
    continuousRoundValue hn (smoothUnitRestrict n f) =
      roundH2Value (smoothRoundH2 (round n) (round_support n) (physicalSmoothTest n f)
        (smooth_physicalSmoothTest n f)) := by
  apply Lp.ext
  have h := (memLp_roundSupport (round_support n) (smooth_physicalSmoothTest n f).continuous).coeFn_toLp
  filter_upwards [continuousRoundValue_ae hn (smoothUnitRestrict n f), round_support n, h]
    with x hx hrad hval
  rw [hx, show roundH2Value (smoothRoundH2 (round n) (round_support n) (physicalSmoothTest n f)
    (smooth_physicalSmoothTest n f)) x = physicalSmoothTest n f x from hval]
  change f.val (roundUnitPoint hn x).val = f.val ((Real.sqrt n)⁻¹ • x)
  rw [roundUnitPoint_on_sphere hn hrad]

theorem continuousRoundValue_shifted_load (hn : 0 < n) (a b : ℝ) (f : SmoothSphereTests n) :
    continuousRoundValue hn (shiftedUnitLoad a (b / (n : ℝ)) f) =
      shiftedRoundLoad a b (smoothRoundH2 (round n) (round_support n) (physicalSmoothTest n f)
        (smooth_physicalSmoothTest n f)) := by
  apply Lp.ext
  have h := shiftedRoundLoad_smooth_ae a b (smooth_physicalSmoothTest n f)
  filter_upwards [continuousRoundValue_ae hn (shiftedUnitLoad a (b / (n : ℝ)) f), round_support n, h]
    with x hx hrad hval
  rw [hx, hval]
  let q := roundUnitPoint hn x
  have hq : ‖q.val‖ = 1 := by simp
  have hr : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have hDilation : (fun y => physicalSmoothTest n f (Real.sqrt n • y)) = f.val := by
    funext y
    simp [physicalSmoothTest, inv_smul_smul₀ hr]
  have hRecover : Real.sqrt n • q.val = x := by
    rw [show q.val = (Real.sqrt n)⁻¹ • x from roundUnitPoint_on_sphere hn hrad, smul_inv_smul₀ hr]
  have hLap := unitLap_dilation hn (smooth_physicalSmoothTest n f) hq
  rw [hDilation, unitDivergence_eq_sphereDivergence, unitGrad_eq_roundGradient, hRecover] at hLap
  change shiftedUnitLoad a (b / (n : ℝ)) f q =
    a * physicalSmoothTest n f x - b * lapS (physicalSmoothTest n f) x
  change roundLaplacian f.val q.val = (n : ℝ) * lapS (physicalSmoothTest n f) x at hLap
  rw [shiftedUnitLoad_apply, hLap,
    show f.val q.val = physicalSmoothTest n f x by rw [roundUnitPoint_on_sphere hn hrad]; rfl]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end YauGap.Selection
