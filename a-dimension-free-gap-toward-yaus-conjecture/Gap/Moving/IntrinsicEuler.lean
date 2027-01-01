module

public import Gap.Moving.IntrinsicHeatGraph
public import Gap.Moving.SpectralConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual intrinsic shift at Euler step size `η`. -/
def intrinsicEulerShift (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) : RoundDomain n ≃L[ℝ] Lp ℝ 2 (weighted ρ) := by
  let T := weightedH2Value p + η • weightedH2L p A h.2.1.continuous
  have he : T = η • (η⁻¹ • weightedH2Value p + weightedH2L p A h.2.1.continuous) := by
    rw [smul_add, smul_inv_smul₀ hη.ne']
  have hb := bijective_intrinsic_shift hn p h (inv_pos.mpr hη)
  have hT : Function.Bijective T := by
    rw [he]
    constructor
    · intro u v huv
      apply hb.injective
      change η • (η⁻¹ • weightedH2Value p + weightedH2L p A h.2.1.continuous) u =
        η • (η⁻¹ • weightedH2Value p + weightedH2L p A h.2.1.continuous) v at huv
      have hc := congrArg (η⁻¹ • ·) huv
      simpa only [inv_smul_smul₀ hη.ne'] using hc
    · intro f
      obtain ⟨u, hu⟩ := hb.surjective (η⁻¹ • f)
      refine ⟨u, ?_⟩
      change η • (η⁻¹ • weightedH2Value p + weightedH2L p A h.2.1.continuous) u = f
      rw [hu, smul_inv_smul₀ hη.ne']
  exact (LinearEquiv.ofBijective T.toLinearMap hT).toContinuousLinearEquivOfContinuous T.continuous

theorem intrinsicEulerShift_apply (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) (u : RoundDomain n) :
    intrinsicEulerShift hn p h hη u = weightedH2Value p u + η • weightedH2L p A h.2.1.continuous u := rfl

def intrinsicEulerStep (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) : Lp ℝ 2 (weighted ρ) →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  (weightedH2Value p).comp (intrinsicEulerShift hn p h hη).symm.toContinuousLinearMap

theorem intrinsicEulerStep_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) (f : Lp ℝ 2 (weighted ρ)) (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr (intrinsicEulerStep hn p h hη f) i =
      (1 + η * (i.1⁻¹ - 1))⁻¹ * (intrinsicCompact hn p h).spectralBasis.repr f i := by
  let b := (intrinsicCompact hn p h).spectralBasis
  let u := (intrinsicEulerShift hn p h hη).symm f
  have he : intrinsicEulerShift hn p h hη u = f := (intrinsicEulerShift hn p h hη).apply_symm_apply f
  have hc : b.repr (intrinsicEulerShift hn p h hη u) i = b.repr f i := congrArg (fun z => b.repr z i) he
  rw [intrinsicEulerShift_apply, map_add, map_smul] at hc
  change b.repr (weightedH2Value p u) i + η * b.repr (weightedH2L p A h.2.1.continuous u) i =
    b.repr f i at hc
  rw [intrinsicL_repr] at hc
  have hc' : (1 + η * (i.1⁻¹ - 1)) * b.repr (weightedH2Value p u) i = b.repr f i := by
    rw [← hc]
    ring
  have hpos : 0 < 1 + η * (i.1⁻¹ - 1) := by
    have := intrinsicFrequency_nonneg hn p h i
    positivity
  change b.repr (weightedH2Value p u) i = _
  rw [← hc', ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem intrinsicEulerIterate_repr (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {η : ℝ} (hη : 0 < η) (m : ℕ) (f : Lp ℝ 2 (weighted ρ))
    (i : (intrinsicCompact hn p h).SpectralIndex) :
    (intrinsicCompact hn p h).spectralBasis.repr ((intrinsicEulerStep hn p h hη)^[m] f) i =
      ((1 + η * (i.1⁻¹ - 1))⁻¹)^m * (intrinsicCompact hn p h).spectralBasis.repr f i := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [Function.iterate_succ_apply', intrinsicEulerStep_repr, hm, pow_succ', mul_assoc]

/-- Implicit Euler approximants converge strongly to the actual spectral heat. -/
theorem tendsto_intrinsicEuler (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : Lp ℝ 2 (weighted ρ)) :
    Tendsto (fun m : ℕ => (intrinsicEulerStep hn p h
      (div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))))^[m+1] f)
      atTop (𝓝 (intrinsicHeatFlow hn p h t f)) := by
  let b := (intrinsicCompact hn p h).spectralBasis
  refine tendsto_of_dominated_hilbert_coordinates b atTop _ _ f 2 ?_ ?_
  · intro i
    simp only [b, intrinsicEulerIterate_repr, intrinsicHeatFlow_repr]
    have he := (Real.tendsto_one_add_div_pow_exp ((t : ℝ) * (i.1⁻¹ - 1))).comp
      (tendsto_add_atTop_nat 1)
    have hne := (Real.exp_pos ((t : ℝ) * (i.1⁻¹ - 1))).ne'
    convert (he.inv₀ hne).mul_const (b.repr f i) using 1
    · funext m
      simp only [Function.comp_apply, inv_pow]
      congr 3
      ring
    · rw [Real.exp_neg]
  · apply Eventually.of_forall
    intro m i
    let η := (t : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hη : 0 < η := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos m))
    have hk := intrinsicFrequency_nonneg hn p h i
    have he : 0 < Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) := Real.exp_pos _
    have hE : Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.coe_nonneg hk))
    have hden : 1 ≤ 1 + η * (i.1⁻¹ - 1) := le_add_of_nonneg_right (mul_nonneg hη.le hk)
    have hI : 0 < (1 + η * (i.1⁻¹ - 1))⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hden)
    have hP : ((1 + η * (i.1⁻¹ - 1))⁻¹)^(m+1) ≤ 1 :=
      pow_le_one₀ hI.le (inv_le_one_of_one_le₀ hden)
    rw [map_sub]
    change |b.repr ((intrinsicEulerStep hn p h hη)^[m+1] f) i -
      b.repr (intrinsicHeatFlow hn p h t f) i| ≤ _
    rw [intrinsicEulerIterate_repr, intrinsicHeatFlow_repr, ← sub_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (pow_nonneg hI.le _), abs_of_pos he]; linarith)

end YauGap.Moving
