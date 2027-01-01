module

public import Gap.Moving.IntrinsicResolvent
public import Gap.Geometry.HalfGraphTools
public import Gap.Selection.WeightedResolvent

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace Topology NNReal

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual unit intrinsic shift, on the same graph as the obstacle. -/
def intrinsicShift (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) :
    RoundDomain n ≃L[ℝ] Lp ℝ 2 (weighted ρ) := by
  let T := weightedH2Value p + weightedH2L p A h.2.1.continuous
  have hT : Function.Bijective T := by
    simpa only [one_smul] using bijective_intrinsic_shift hn p h (a := 1) zero_lt_one
  exact (LinearEquiv.ofBijective T.toLinearMap hT).toContinuousLinearEquivOfContinuous T.continuous

theorem intrinsicShift_apply (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) :
    intrinsicShift hn p h u = weightedH2Value p u + weightedH2L p A h.2.1.continuous u := rfl

def intrinsicResolvent (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) :
    Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  (weightedH2Value p).comp (intrinsicShift hn p h).symm.toContinuousLinearMap

private theorem dense_weighted_value (hn : 0 < n) (p : RoundDensityBounds ρ) :
    DenseRange (weightedH2Value p) := by
  have hv : DenseRange (roundH2Value : RoundDomain n →L[ℝ] Lp ℝ 2 (round n)) := by
    convert denseRange_shiftedRoundLoad hn (a := 1) (b := 0) zero_lt_one le_rfl using 1
    funext u
    simp [shiftedRoundLoad]
  exact p.volumeToWeighted.surjective.denseRange.comp hv p.volumeToWeighted.continuous

theorem intrinsicResolvent_symm (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) :
    (intrinsicResolvent hn p h).IsSymmetric := by
  intro f g
  let T := intrinsicShift hn p h
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let u := T.symm f
  let v := T.symm g
  have hf : V u + L u = f := T.apply_symm_apply f
  have hg : V v + L v = g := T.apply_symm_apply g
  change ⟪V u, g⟫_ℝ = ⟪f, V v⟫_ℝ
  rw [← hf, ← hg, inner_add_left, inner_add_right,
    show ⟪V u, L v⟫_ℝ = ⟪L v, V u⟫_ℝ from real_inner_comm _ _,
    weighted_graph_L_symm hn h p v u]

theorem intrinsicResolvent_pos (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (f : Lp ℝ 2 (weighted ρ)) (hf : f ≠ 0) : 0 < ⟪f, intrinsicResolvent hn p h f⟫_ℝ := by
  let T := intrinsicShift hn p h
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let u := T.symm f
  have he : V u + L u = f := T.apply_symm_apply f
  have hu : V u ≠ 0 := by
    intro hv
    have hL : L u = f := by simpa [hv] using he
    let S : Set (Lp ℝ 2 (weighted ρ)) := {g | ⟪f, g⟫_ℝ = 0}
    have hS : IsClosed S := isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hOrth : f ∈ S := closure_minimal (by
      rintro _ ⟨v,rfl⟩
      change ⟪f, V v⟫_ℝ = 0
      rw [← hL, weighted_graph_L_symm hn h p u v, hv, inner_zero_right])
      hS (dense_weighted_value hn p f)
    exact hf (inner_self_eq_zero.mp hOrth)
  change 0 < ⟪f, V u⟫_ℝ
  rw [← he, inner_add_left, real_inner_self_eq_norm_sq,
    show ⟪L u, V u⟫_ℝ = ⟪V u, L u⟫_ℝ from real_inner_comm _ _]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
    (weighted_value_pair_nonneg hn p h (zero_le_one (α := ℝ)) u).1

theorem intrinsicResolvent_contracts (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (f : Lp ℝ 2 (weighted ρ)) : ‖intrinsicResolvent hn p h f‖ ≤ ‖f‖ := by
  let T := intrinsicShift hn p h
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let u := T.symm f
  have he : V u + L u = f := T.apply_symm_apply f
  change ‖V u‖ ≤ ‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← he, norm_add_sq_real]
  linarith only [(weighted_value_pair_nonneg hn p h (zero_le_one (α := ℝ)) u).1, sq_nonneg ‖L u‖]

/-- The compact self-adjoint operator determining the intrinsic spectral heat. -/
def intrinsicCompact (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) :
    PositiveCompact (Lp ℝ 2 (weighted ρ)) where
  op := intrinsicResolvent hn p h
  compact := (compact_weightedH2Value hn p).comp_clm (intrinsicShift hn p h).symm.toContinuousLinearMap
  symmetric := intrinsicResolvent_symm hn p h
  positive := intrinsicResolvent_pos hn p h

theorem intrinsicEigenvalue_le_one (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (i : (intrinsicCompact hn p h).SpectralIndex) : i.1 ≤ 1 := by
  let T := intrinsicCompact hn p h
  have he : ‖T.op (T.spectralBasis i)‖ ≤ ‖T.spectralBasis i‖ :=
    intrinsicResolvent_contracts hn p h (T.spectralBasis i)
  rwa [T.op_spectralBasis, norm_smul, Real.norm_eq_abs,
    abs_of_pos (T.spectralValue_pos i), T.spectralBasis.orthonormal.1, mul_one] at he

theorem intrinsicFrequency_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (i : (intrinsicCompact hn p h).SpectralIndex) : 0 ≤ i.1⁻¹ - 1 :=
  sub_nonneg.mpr (by
    rw [← one_div, le_div_iff₀ ((intrinsicCompact hn p h).spectralValue_pos i), one_mul]
    exact intrinsicEigenvalue_le_one hn p h i)

end YauGap.Moving
