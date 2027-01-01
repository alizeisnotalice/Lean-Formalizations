module

public import Gap.Moving.IntrinsicEuler
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Geometry YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsicEulerShift_positive_part_test (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {η : ℝ} (hη : 0 < η) {k : ℝ≥0}
    (hk : LipschitzWith k Real.smoothTransition) (u : RoundDomain n) :
    let v := weightedH2Value p u
    let t := hk.compLp Real.smoothTransition.zero v
    ⟪t, v⟫_ℝ ≤ ⟪t, intrinsicEulerShift hn p h hη u⟫_ℝ := by
  let φ := Real.smoothTransition
  let T (v : RoundDomain n) := hk.compLp Real.smoothTransition.zero (weightedH2Value p v)
  have hT : Continuous T :=
    (hk.continuous_compLp Real.smoothTransition.zero).comp (weightedH2Value p).continuous
  let F := intrinsicEulerShift hn p h hη
  let S : Set (RoundDomain n) := {v | ⟪T v, weightedH2Value p v⟫_ℝ ≤ ⟪T v, F v⟫_ℝ}
  have hS : IsClosed S := isClosed_le
    (hT.inner (weightedH2Value p).continuous) (hT.inner F.continuous)
  change u ∈ S
  refine closure_minimal ?_ hS (smoothRoundH2_denseRange (round_support n) u)
  rintro _ ⟨g, rfl⟩
  let f : Amb n → ℝ := g.val
  have hf : ContDiff ℝ ∞ f := SmoothSphereTests.smooth g
  let w := smoothRoundH2 (round n) (round_support n) f hf
  let v := weightedH2Value p w
  let t := T w
  let L := weightedH2L p A h.2.1.continuous
  change ⟪t, v⟫_ℝ ≤ ⟪t, intrinsicEulerShift hn p h hη w⟫_ℝ
  rw [intrinsicEulerShift_apply, inner_add_right, real_inner_smul_right, le_add_iff_nonneg_right]
  apply mul_nonneg hη.le
  have hval : t =ᵐ[weighted ρ] fun x => φ (f x) :=
    (hk.coeFn_compLp Real.smoothTransition.zero v).trans
      ((weightedH2Value_smooth_ae p hf).mono fun x hx => congrArg φ hx)
  have hLc : ⟪t, L w⟫_ℝ = ∫ x, φ (f x) * Lop A f x ∂weighted ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hval, weightedH2L_smooth_ae p h.2.1.continuous hf] with x hx hy
    rw [hx, show L w x = Lop A f x from hy, Real.inner_apply]
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφf : ContDiff ℝ ∞ (φ ∘ f) := hφ.comp hf
  change 0 ≤ ⟪t, L w⟫_ℝ
  rw [hLc]
  change 0 ≤ ∫ x, (φ ∘ f) x * Lop A f x ∂weighted ρ
  rw [← mixedEnergy_eq_integral_Lop hn h hf hφf]
  apply integral_nonneg_of_ae
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  change 0 ≤ ⟪A x (gradient f x), gradient (φ ∘ f) x⟫_ℝ
  have hg : gradient (φ ∘ f) x = deriv φ (f x) • gradient f x := by
    unfold gradient
    rw [((hφ.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv, map_smul]
  rw [hg, real_inner_smul_right]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (hx.2.2.1 _)

/-- The actual intrinsic resolvent satisfies the maximum principle. -/
theorem intrinsicEulerShift_nonpos_implies_value_nonpos (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {η : ℝ} (hη : 0 < η) {u : RoundDomain n}
    (hu : intrinsicEulerShift hn p h hη u ≤ 0) : weightedH2Value p u ≤ 0 := by
  obtain ⟨k, hk⟩ := smoothTransition_lipschitz
  let v := weightedH2Value p u
  let t := hk.compLp Real.smoothTransition.zero v
  let z := intrinsicEulerShift hn p h hη u
  have hT := hk.coeFn_compLp Real.smoothTransition.zero v
  have hz : ∀ᵐ x ∂weighted ρ, z x ≤ 0 := by
    have hneg : ∀ᵐ x ∂weighted ρ, z x ≤ (0 : Lp ℝ 2 (weighted ρ)) x :=
      (Lp.coeFn_le _ _).mpr hu
    filter_upwards [hneg, Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx h0
    exact hx.trans_eq h0
  have hnonpos : ⟪t, z⟫_ℝ ≤ 0 := by
    rw [L2.inner_def]
    apply integral_nonpos_of_ae
    filter_upwards [hT, hz] with x hx hy
    rw [Real.inner_apply, show t x = Real.smoothTransition (v x) from hx]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) hy
  have hvpos : ∀ᵐ x ∂weighted ρ, 0 ≤ ⟪t x, v x⟫_ℝ := by
    filter_upwards [hT] with x hx
    rw [Real.inner_apply, show t x = Real.smoothTransition (v x) from hx]
    rcases le_or_gt 0 (v x) with hpos | hneg
    · exact mul_nonneg (Real.smoothTransition.nonneg _) hpos
    · rw [Real.smoothTransition.zero_of_nonpos hneg.le, zero_mul]
  have htest : ⟪t, v⟫_ℝ ≤ 0 :=
    (intrinsicEulerShift_positive_part_test hn p h hη hk u).trans hnonpos
  rw [L2.inner_def] at htest
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hvpos (L2.integrable_inner _ _)).mp
    (le_antisymm htest (integral_nonneg_of_ae hvpos))
  change v ≤ 0
  rw [← Lp.coeFn_le]
  filter_upwards [hzero, hT, Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx hy h0
  rw [h0]
  by_contra! hpos
  rw [Real.inner_apply, show t x = Real.smoothTransition (v x) from hy] at hx
  exact (mul_pos (Real.smoothTransition.pos_of_pos hpos) hpos).ne' hx

theorem intrinsicEulerStep_monotone (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) : Monotone (intrinsicEulerStep hn p h hη) := by
  intro f g hfg
  rw [← sub_nonpos, ← map_sub]
  let u := (intrinsicEulerShift hn p h hη).symm (f-g)
  have hu : intrinsicEulerShift hn p h hη u ≤ 0 :=
    ((intrinsicEulerShift hn p h hη).apply_symm_apply (f-g)).trans_le (sub_nonpos.mpr hfg)
  exact intrinsicEulerShift_nonpos_implies_value_nonpos hn p h hη hu

/-- Order preservation for the actual heat, via the maximum principle and
the strong implicit Euler limit. -/
theorem intrinsicHeatFlow_monotone (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) : Monotone (intrinsicHeatFlow hn p h t) := by
  intro f g hfg
  by_cases ht : t = 0
  · simpa only [ht, intrinsicHeatFlow_zero] using hfg
  have ht' : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
  apply le_of_tendsto_of_tendsto' (tendsto_intrinsicEuler hn p h t ht' f)
    (tendsto_intrinsicEuler hn p h t ht' g)
  intro m
  exact ((intrinsicEulerStep_monotone hn p h
    (div_pos ht' (Nat.cast_pos.mpr (Nat.succ_pos m)))).iterate (m+1)) hfg

theorem intrinsicHeatFlow_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) {f : Lp ℝ 2 (weighted ρ)} (hf : 0 ≤ f) : 0 ≤ intrinsicHeatFlow hn p h t f := by
  simpa only [map_zero] using intrinsicHeatFlow_monotone hn p h t hf

theorem intrinsicHeatFlow_abs_le (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (f : Lp ℝ 2 (weighted ρ)) :
    |intrinsicHeatFlow hn p h t f| ≤ intrinsicHeatFlow hn p h t |f| := by
  rw [abs_le']
  constructor
  · exact intrinsicHeatFlow_monotone hn p h t (le_abs_self f)
  · rw [← map_neg]
    exact intrinsicHeatFlow_monotone hn p h t (neg_le_abs f)

theorem intrinsicHeatFlow_fixes_kernel (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) {u : RoundDomain n} (hu : weightedH2L p A h.2.1.continuous u = 0) :
    intrinsicHeatFlow hn p h t (weightedH2Value p u) = weightedH2Value p u := by
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicHeatFlow_repr]
  have hL := intrinsicL_repr hn p h u i
  rw [hu, map_zero] at hL
  change 0 = (i.1⁻¹ - 1) * b.repr (weightedH2Value p u) i at hL
  rcases mul_eq_zero.mp hL.symm with hκ | hzero
  · simp only [hκ, mul_zero, neg_zero, Real.exp_zero, one_mul, b]
  · rw [hzero, mul_zero]

theorem weightedH2L_constant (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (c : ℝ) :
    weightedH2L p A h.2.1.continuous
      (smoothRoundH2 (round n) (round_support n) (fun _ => c) contDiff_const) = 0 := by
  apply Lp.ext
  filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous
    (contDiff_const (c := c) : ContDiff ℝ ∞ (fun _ : Amb n => c)),
    Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx hy
  rw [hx, hy]
  have hd : gradS (fun _ : Amb n => c) = fun _ => 0 := by
    funext y
    simp [gradS, gradient, fderiv_const_apply]
  simp [Lop, hessS, hd, covD, fderiv_const_apply]

theorem intrinsicHeatFlow_fixes_constants (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (c : ℝ) :
    let u := smoothRoundH2 (round n) (round_support n) (fun _ => c) contDiff_const
    intrinsicHeatFlow hn p h t (weightedH2Value p u) = weightedH2Value p u :=
  intrinsicHeatFlow_fixes_kernel hn p h t (weightedH2L_constant p h c)

theorem intrinsicEulerStep_fixes_constants (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) (c : ℝ) :
    let u := smoothRoundH2 (round n) (round_support n) (fun _ => c) contDiff_const
    intrinsicEulerStep hn p h hη (weightedH2Value p u) = weightedH2Value p u := by
  let u := smoothRoundH2 (round n) (round_support n) (fun _ => c) contDiff_const
  have he : intrinsicEulerShift hn p h hη u = weightedH2Value p u := by
    rw [intrinsicEulerShift_apply, weightedH2L_constant p h c, smul_zero, add_zero]
  have hU : (intrinsicEulerShift hn p h hη).symm (weightedH2Value p u) = u := by
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
  change weightedH2Value p ((intrinsicEulerShift hn p h hη).symm (weightedH2Value p u)) = weightedH2Value p u
  rw [hU]

end YauGap.Moving
