module

public import Gap.Moving.BochnerBridge
public import YauGap.Hodge.LaplaceRange

@[expose] public noncomputable section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

open YauGap.Hodge YauGap.Limit YauGap.Geometry

variable {n : ℕ}

/-- Restriction of smooth ambient scalar tests to the old unit sphere. -/
def smoothUnitRestrict (n : ℕ) : SmoothSphereTests n →ₗ[ℝ] C(RoundSphere n, ℝ) where
  toFun f := roundRestrict f.val (SmoothSphereTests.smooth f).continuous
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The genuine constant-coefficient round `a - b Δ` load at radius one. -/
def shiftedUnitLoad (a b : ℝ) : SmoothSphereTests n →ₗ[ℝ] C(RoundSphere n, ℝ) :=
  a • smoothUnitRestrict n - b • roundLaplaceLinear n

theorem shiftedUnitLoad_apply (a b : ℝ) (f : SmoothSphereTests n) (x : RoundSphere n) :
    shiftedUnitLoad a b f x = a * f.val x.val - b * roundLaplacian f.val x.val := by
  simp [shiftedUnitLoad, smoothUnitRestrict, roundLaplaceLinear, roundRestrict, smul_eq_mul]

private def zonalTest (u : Amb n) (k : ℕ) : SmoothSphereTests n :=
  ⟨fun q => ⟪u, q⟫_ℝ ^ k, by
    change ContDiff ℝ ∞ (fun q => ⟪u, q⟫_ℝ ^ k)
    exact (innerSL ℝ u).contDiff.pow k⟩

/-- Each zonal power is an exact load for a smooth solution, by the genuine
triangular Laplace formulas. The positive zeroth-order term handles constants. -/
theorem zonal_mem_shiftedUnitLoad_range {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (u : Amb n) (k : ℕ) :
    zonalLinear n u ^ k ∈ (shiftedUnitLoad a b).range := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨⟨fun _ => a⁻¹, show ContDiff ℝ ∞ (fun _ : Amb n => a⁻¹) from contDiff_const⟩, ?_⟩
    ext x
    rw [shiftedUnitLoad_apply]
    have he : roundLaplacian (fun _ : Amb n => a⁻¹) x.val = 0 := by
      have hg : roundGradient (fun _ : Amb n => a⁻¹) = fun _ => 0 := by
        funext q
        simp [roundGradient, gradient, roundProjection]
      rw [roundLaplacian, hg]
      simp [sphereDivergence]
    simp [he, mul_inv_cancel₀ ha.ne']
  | one =>
    let d := a + b * ((n : ℝ) + 1)
    have hd : d ≠ 0 := by
      unfold d
      positivity
    have he : shiftedUnitLoad a b (zonalTest u 1) = d • zonalLinear n u := by
      ext x
      rw [shiftedUnitLoad_apply, smul_apply, smul_eq_mul]
      change a * ⟪u, x.val⟫_ℝ ^ 1 - b * roundLaplacian (fun q => ⟪u, q⟫_ℝ ^ 1) x.val =
        d * ⟪u, x.val⟫_ℝ
      have hx : ‖x.val‖ = 1 := by simp
      simp only [pow_one, roundLaplacian_zonal_one u hx]
      unfold d
      ring
    refine ⟨d⁻¹ • zonalTest u 1, ?_⟩
    rw [map_smul, he, inv_smul_smul₀ hd, pow_one]
  | more k hk _ =>
    obtain ⟨g, hg⟩ := hk
    let A := ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖u‖ ^ 2
    let D := a + b * (((k : ℝ) + 2) * ((k : ℝ) + n + 2))
    have hD : D ≠ 0 := by
      unfold D
      positivity
    have he : shiftedUnitLoad a b (zonalTest u (k + 2)) =
        D • (zonalLinear n u ^ (k + 2)) - (b * A) • (zonalLinear n u ^ k) := by
      ext x
      rw [shiftedUnitLoad_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      change a * ⟪u, x.val⟫_ℝ ^ (k + 2) - b *
          roundLaplacian (fun q => ⟪u, q⟫_ℝ ^ (k + 2)) x.val =
        D * ⟪u, x.val⟫_ℝ ^ (k + 2) - (b * A) * ⟪u, x.val⟫_ℝ ^ k
      have hx : ‖x.val‖ = 1 := by simp
      rw [roundLaplacian_zonal_pow u k hx]
      unfold A D
      ring
    refine ⟨D⁻¹ • (zonalTest u (k + 2) + (b * A) • g), ?_⟩
    rw [map_smul, map_add, map_smul, he, hg, sub_add_cancel, inv_smul_smul₀ hD]

/-- The classical smooth range of the genuine constant-coefficient round
operator is dense in continuous loads, in their uniform norm. -/
theorem denseRange_shiftedUnitLoad {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    DenseRange (shiftedUnitLoad (n := n) a b) := by
  have hs : powerSpan (zonalLinear n).range ≤ (shiftedUnitLoad a b).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, k⟩, rfl⟩
    obtain ⟨u, hu⟩ := f.property
    change (f : C(RoundSphere n, ℝ)) ^ k ∈ (shiftedUnitLoad a b).range
    rw [← hu]
    exact zonal_mem_shiftedUnitLoad_range ha hb u k
  intro x
  apply closure_mono hs
  change x ∈ (powerSpan (zonalLinear n).range).topologicalClosure
  rw [zonalLinear_powerSpan_dense]
  exact Submodule.mem_top

end YauGap.Moving
