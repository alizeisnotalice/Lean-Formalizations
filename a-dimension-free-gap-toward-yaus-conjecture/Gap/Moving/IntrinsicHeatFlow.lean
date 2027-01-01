module

public import Gap.Moving.IntrinsicHeat
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Coordinate multiplication on square-summable real families. -/
def boundedDiagonal {ι : Type*} (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 := by
  have hbound (u : lp (fun _ : ι => ℝ) 2) (i : ι) :
      ‖a i * u i‖ ≤ C * ‖u i‖ := by
    rw [norm_mul, Real.norm_eq_abs (a i)]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  let F (u : lp (fun _ : ι => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
    ⟨fun i => a i * u i, (C • u).memℓp.mono' fun i => by
      change ‖a i * u i‖ ≤ ‖C * u i‖
      rw [norm_mul C (u i), Real.norm_eq_abs C, abs_of_nonneg hC]
      exact hbound u i⟩
  let D : lp (fun _ : ι => ℝ) 2 →ₗ[ℝ] lp (fun _ : ι => ℝ) 2 :=
    { toFun := F
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        change a i * (u i + v i) = a i * u i + a i * v i
        exact mul_add _ _ _
      map_smul' := by
        intro d u
        apply lp.ext
        funext i
        change a i * (d * u i) = d * (a i * u i)
        exact mul_left_comm _ _ _ }
  exact D.mkContinuous C (fun u => by
    have hh : ‖D u‖ ≤ ‖C • u‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖a i * u i‖ ≤ ‖C * u i‖
      rw [norm_mul C (u i), Real.norm_eq_abs C, abs_of_nonneg hC]
      exact hbound u i
    simpa only [norm_smul, Real.norm_eq_abs C, abs_of_nonneg hC] using hh)

@[simp]
theorem boundedDiagonal_apply {ι : Type*} (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) (u : lp (fun _ : ι => ℝ) 2) (i : ι) :
    boundedDiagonal a C hC ha u i = a i * u i := rfl

/-- Intrinsic heat on the original weighted (L^2) of the smooth stress,
using the spectrum of its actual elliptic resolvent. -/
def intrinsicHeatFlow (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) : Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ) := by
  let T := intrinsicCompact hn p h
  let b := T.spectralBasis
  let a := fun i : T.SpectralIndex => Real.exp (-((t : ℝ) * (i.1⁻¹ - 1)))
  have ha (i : T.SpectralIndex) : |a i| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg t.coe_nonneg (intrinsicFrequency_nonneg hn p h i))
  exact b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedDiagonal a 1 zero_le_one ha).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem intrinsicHeatFlow_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (f : Lp ℝ 2 (weighted ρ)) (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr (intrinsicHeatFlow hn p h t f) i =
        Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) *
          (intrinsicCompact hn p h).spectralBasis.repr f i := by
  simp only [intrinsicHeatFlow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    boundedDiagonal_apply]

theorem intrinsicHeatFlow_zero (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (f : Lp ℝ 2 (weighted ρ)) : intrinsicHeatFlow hn p h 0 f = f := by
  apply (intrinsicCompact hn p h).spectralBasis.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicHeatFlow_repr]
  simp

theorem intrinsicHeatFlow_add (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (s t : ℝ≥0) (f : Lp ℝ 2 (weighted ρ)) :
    intrinsicHeatFlow hn p h (s + t) f = intrinsicHeatFlow hn p h s (intrinsicHeatFlow hn p h t f) := by
  apply (intrinsicCompact hn p h).spectralBasis.repr.injective
  apply lp.ext
  funext i
  simp only [intrinsicHeatFlow_repr, NNReal.coe_add, add_mul, neg_add, Real.exp_add, mul_assoc]

theorem intrinsicHeatFlow_contracts (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (f : Lp ℝ 2 (weighted ρ)) : ‖intrinsicHeatFlow hn p h t f‖ ≤ ‖f‖ := by
  let b := (intrinsicCompact hn p h).spectralBasis
  rw [← b.repr.norm_map (intrinsicHeatFlow hn p h t f), ← b.repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro i
  have he := intrinsicHeatFlow_repr hn p h t f i
  change ‖b.repr (intrinsicHeatFlow hn p h t f) i‖ ≤ ‖b.repr f i‖
  rw [he, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.coe_nonneg (intrinsicFrequency_nonneg hn p h i))))

/-- Resolvent eigenvectors are actual graph eigenvectors with inverse
frequency (1/lambda-1), not abstract replacements for the stress. -/
theorem intrinsicGraphEigenvector (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (i : (intrinsicCompact hn p h).SpectralIndex) :
    ∃ u : RoundDomain n, weightedH2Value p u = (intrinsicCompact hn p h).spectralBasis i ∧
      weightedH2L p A h.2.1.continuous u = (i.1⁻¹ - 1) • (intrinsicCompact hn p h).spectralBasis i := by
  let T := intrinsicCompact hn p h
  let f := T.spectralBasis i
  let b := intrinsicShift hn p h
  let y := b.symm f
  let u := i.1⁻¹ • y
  have hV : weightedH2Value p y = i.1 • f := T.op_spectralBasis i
  have hF : weightedH2Value p y + weightedH2L p A h.2.1.continuous y = f :=
    b.apply_symm_apply f
  have hL : weightedH2L p A h.2.1.continuous y = f - i.1 • f := by
    rw [hV] at hF
    exact eq_sub_of_add_eq' hF
  refine ⟨u, ?_, ?_⟩
  · rw [show u = i.1⁻¹ • y from rfl, map_smul, hV, inv_smul_smul₀ (T.spectralValue_pos i).ne']
  · rw [show u = i.1⁻¹ • y from rfl, map_smul, hL, smul_sub,
      inv_smul_smul₀ (T.spectralValue_pos i).ne', sub_smul, one_smul]

end YauGap.Moving
