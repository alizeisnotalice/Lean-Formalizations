module

public import Gap.Moving.IntrinsicHeatFlow

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsicResolvent_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (f : Lp ℝ 2 (weighted ρ)) (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr (intrinsicResolvent hn p h f) i =
      i.1 * (intrinsicCompact hn p h).spectralBasis.repr f i := by
  let T := intrinsicCompact hn p h
  let b := T.spectralBasis
  change b.repr (T.op f) i = i.1 * b.repr f i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  calc
    _ = ⟪T.op (T.spectralBasis i), f⟫_ℝ := (T.symmetric (T.spectralBasis i) f).symm
    _ = _ := by rw [T.op_spectralBasis, real_inner_smul_left]

theorem intrinsicShift_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr (intrinsicShift hn p h u) i =
      i.1⁻¹ * (intrinsicCompact hn p h).spectralBasis.repr (weightedH2Value p u) i := by
  have he := intrinsicResolvent_repr hn p h (intrinsicShift hn p h u) i
  have hv : intrinsicResolvent hn p h (intrinsicShift hn p h u) = weightedH2Value p u := by
    simp [intrinsicResolvent]
  rw [hv] at he
  rw [he, ← mul_assoc, inv_mul_cancel₀ ((intrinsicCompact hn p h).spectralValue_pos i).ne',
    one_mul]

theorem intrinsicL_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr (weightedH2L p A h.2.1.continuous u) i =
      (i.1⁻¹ - 1) * (intrinsicCompact hn p h).spectralBasis.repr (weightedH2Value p u) i := by
  let b := (intrinsicCompact hn p h).spectralBasis
  have he := intrinsicShift_repr hn p h u i
  rw [intrinsicShift_apply, map_add] at he
  change b.repr (weightedH2Value p u) i + b.repr (weightedH2L p A h.2.1.continuous u) i = _ at he
  change b.repr (weightedH2L p A h.2.1.continuous u) i = _
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq' he

theorem weightedH2Value_injective (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) :
    Function.Injective (weightedH2Value p) := by
  intro u v he
  apply (intrinsicShift hn p h).injective
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicShift_repr, intrinsicShift_repr, he]

theorem heat_decay_mul_le {t k : ℝ} (ht : 0 < t) (hk : 0 ≤ k) :
    |(k+1) * Real.exp (-(t * k))| ≤ 1 + t⁻¹ := by
  have hE : Real.exp (-(t * k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hk))
  have hK : t * (k * Real.exp (-(t * k))) ≤ 1 := by
    rw [← mul_assoc]
    have he : t*k ≤ Real.exp (t*k) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le), add_mul, one_mul]
  have hK' : k * Real.exp (-(t*k)) ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht, mul_comm]
    exact hK
  linarith only [hK', hE]

/-- Positive-time intrinsic heat has an actual round H² representative. -/
def intrinsicHeatGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) : Lp ℝ 2 (weighted ρ) →L[ℝ] RoundDomain n := by
  let T := intrinsicCompact hn p h
  let b := T.spectralBasis
  let a := fun i : T.SpectralIndex => i.1⁻¹ * Real.exp (-((t : ℝ) * (i.1⁻¹ - 1)))
  have ha (i : T.SpectralIndex) : |a i| ≤ 1 + (t : ℝ)⁻¹ := by
    have hh := heat_decay_mul_le ht (intrinsicFrequency_nonneg hn p h i)
    simpa only [sub_add_cancel] using hh
  exact (intrinsicShift hn p h).symm.toContinuousLinearMap.comp
    (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((boundedDiagonal a (1 + (t : ℝ)⁻¹) (by positivity) ha).comp
        b.repr.toContinuousLinearEquiv.toContinuousLinearMap))

theorem intrinsicHeatGraph_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : Lp ℝ 2 (weighted ρ))
    (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr
      (intrinsicShift hn p h (intrinsicHeatGraph hn p h t ht f)) i =
        (i.1⁻¹ * Real.exp (-((t : ℝ) * (i.1⁻¹ - 1)))) *
          (intrinsicCompact hn p h).spectralBasis.repr f i := by
  simp only [intrinsicHeatGraph, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, boundedDiagonal_apply]

theorem value_intrinsicHeatGraph (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : Lp ℝ 2 (weighted ρ)) :
    weightedH2Value p (intrinsicHeatGraph hn p h t ht f) = intrinsicHeatFlow hn p h t f := by
  let T := intrinsicCompact hn p h
  let b := T.spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicHeatFlow_repr]
  have he := intrinsicHeatGraph_repr hn p h t ht f i
  rw [intrinsicShift_repr, mul_assoc] at he
  exact mul_left_cancel₀ (inv_ne_zero (T.spectralValue_pos i).ne') he

theorem intrinsicL_intrinsicHeatGraph_repr (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : Lp ℝ 2 (weighted ρ))
    (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr
      (weightedH2L p A h.2.1.continuous (intrinsicHeatGraph hn p h t ht f)) i =
        (i.1⁻¹ - 1) * (Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) *
          (intrinsicCompact hn p h).spectralBasis.repr f i) := by
  rw [intrinsicL_repr, value_intrinsicHeatGraph, intrinsicHeatFlow_repr]

end YauGap.Moving
