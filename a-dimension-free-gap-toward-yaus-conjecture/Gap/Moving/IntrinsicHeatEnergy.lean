module

public import Gap.Moving.IntrinsicHeatGraph

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual stress energy is given by the spectral energy of its heat. -/
theorem intrinsic_graph_energy_hasSum (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (q : RoundDomain n) :
    HasSum (fun i : (intrinsicCompact hn p h).SpectralIndex =>
      (i.1⁻¹ - 1) * ((intrinsicCompact hn p h).spectralBasis.repr (weightedH2Value p q) i)^2)
      ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ := by
  let b := (intrinsicCompact hn p h).spectralBasis
  rw [← b.repr.inner_map_map]
  have he := lp.hasSum_inner (𝕜 := ℝ) (b.repr (weightedH2L p A h.2.1.continuous q)) (b.repr (weightedH2Value p q))
  convert he using 1
  funext i
  change _ = ⟪b.repr (weightedH2L p A h.2.1.continuous q) i, b.repr (weightedH2Value p q) i⟫_ℝ
  rw [Real.inner_apply, intrinsicL_repr]
  ring

theorem one_sub_exp_neg_sq_le {x : ℝ} (hx : 0 ≤ x) : (1 - Real.exp (-x))^2 ≤ x := by
  have h₁ : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have h₂ : 1 - Real.exp (-x) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have h₃ : 1 - Real.exp (-x) ≤ x := by linarith only [Real.add_one_le_exp (-x)]
  rw [pow_two]
  exact (mul_le_of_le_one_left h₁ h₂).trans h₃

/-- Dimension-independent displacement bound for the genuine stress heat. -/
theorem intrinsic_heat_displacement (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (q : RoundDomain n) :
    ‖intrinsicHeatFlow hn p h t (weightedH2Value p q) - weightedH2Value p q‖^2 ≤
      (t : ℝ) * ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ := by
  let b := (intrinsicCompact hn p h).spectralBasis
  let f := weightedH2Value p q
  let d := intrinsicHeatFlow hn p h t f - f
  have hL := lp.hasSum_inner (𝕜 := ℝ) (b.repr d) (b.repr d)
  have hR := (intrinsic_graph_energy_hasSum hn p h q).mul_left (t : ℝ)
  change ‖d‖^2 ≤ _
  rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map, ← hL.tsum_eq, ← hR.tsum_eq]
  apply hL.summable.tsum_le_tsum _ hR.summable
  intro i
  change ⟪b.repr d i, b.repr d i⟫_ℝ ≤
    (t : ℝ) * ((i.1⁻¹ - 1) * (b.repr f i)^2)
  have hd : b.repr d i =
      (Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) - 1) * b.repr f i := by
    change b.repr (intrinsicHeatFlow hn p h t f - f) i = _
    rw [map_sub]
    change b.repr (intrinsicHeatFlow hn p h t f) i - b.repr f i = _
    rw [intrinsicHeatFlow_repr, sub_mul, one_mul]
  rw [Real.inner_apply, hd, ← pow_two, mul_pow]
  have he := mul_le_mul_of_nonneg_right
    (one_sub_exp_neg_sq_le (mul_nonneg t.coe_nonneg (intrinsicFrequency_nonneg hn p h i)))
    (sq_nonneg (b.repr f i))
  have hs : (Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) - 1)^2 =
      (1 - Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))))^2 := by ring
  rwa [hs, ← mul_assoc]

theorem intrinsic_heat_energy_contracts (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (q : RoundDomain n) :
    ⟪weightedH2L p A h.2.1.continuous
        (intrinsicHeatGraph hn p h t ht (weightedH2Value p q)),
      weightedH2Value p (intrinsicHeatGraph hn p h t ht (weightedH2Value p q))⟫_ℝ ≤
      ⟪weightedH2L p A h.2.1.continuous q, weightedH2Value p q⟫_ℝ := by
  let f := weightedH2Value p q
  let v := intrinsicHeatGraph hn p h t ht f
  let b := (intrinsicCompact hn p h).spectralBasis
  have hl := intrinsic_graph_energy_hasSum hn p h v
  have hr := intrinsic_graph_energy_hasSum hn p h q
  change ⟪weightedH2L p A h.2.1.continuous v, weightedH2Value p v⟫_ℝ ≤ _
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply hl.summable.tsum_le_tsum _ hr.summable
  intro i
  change (i.1⁻¹ - 1) * (b.repr (weightedH2Value p v) i)^2 ≤ (i.1⁻¹ - 1) * (b.repr f i)^2
  rw [value_intrinsicHeatGraph, intrinsicHeatFlow_repr, mul_pow]
  have hk := intrinsicFrequency_nonneg hn p h i
  have he : Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.coe_nonneg hk))
  have he₂ : Real.exp (-((t : ℝ) * (i.1⁻¹ - 1)))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (Real.exp_pos _).le he 2
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) he₂) hk

end YauGap.Moving
