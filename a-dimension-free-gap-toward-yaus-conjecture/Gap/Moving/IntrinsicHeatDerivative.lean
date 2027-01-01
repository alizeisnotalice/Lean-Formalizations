module

public import Gap.Moving.IntrinsicHeatContinuity
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem exp_coordinate_hasDerivAt (k a t : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-(r*k)) * a) (-(Real.exp (-(t*k)) * (k*a))) t := by
  have h₁ : HasDerivAt (fun r : ℝ => -(r*k)) (-k) t := by
    have he : (fun r : ℝ => -(r*k)) = (fun r : ℝ => r * (-k)) := funext fun r => (mul_neg r k).symm
    rw [he]
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (-k)
  have h₂ := h₁.exp.mul_const a
  have he : Real.exp (-(t*k)) * (-k) * a = -(Real.exp (-(t*k)) * (k*a)) := by ring
  rwa [he] at h₂

theorem exp_coordinate_slope_bound {k a r t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    |slope (fun u : ℝ => Real.exp (-(u*k)) * a) t r| ≤ |k*a| := by
  let f := fun u : ℝ => Real.exp (-(u*k)) * a
  have hf (u : ℝ) : HasDerivAt f (-(Real.exp (-(u*k)) * (k*a))) u :=
    exp_coordinate_hasDerivAt k a u
  have hd : ∀ u ∈ Ici (0 : ℝ), ‖deriv f u‖ ≤ |k*a| := by
    intro u hu
    rw [(hf u).deriv, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu hk)))
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hf u).differentiableAt) hd (convex_Ici _) ht hr
  change |slope f t r| ≤ _
  by_cases he : r = t
  · rw [he, slope_same, abs_zero]
    exact abs_nonneg _
  rw [slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))]
  simpa only [Real.norm_eq_abs] using hL

/-- Differentiation of the actual intrinsic heat on graph-valued data. -/
theorem intrinsicHeatFlow_hasDerivAt_graph (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (q : RoundDomain n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal (weightedH2Value p q))
      (-intrinsicHeatFlow hn p h t.toNNReal (weightedH2L p A h.2.1.continuous q)) t := by
  let b := (intrinsicCompact hn p h).spectralBasis
  let f := weightedH2Value p q
  let d := weightedH2L p A h.2.1.continuous q
  let U := fun r : ℝ => intrinsicHeatFlow hn p h r.toNNReal f
  let v := -intrinsicHeatFlow hn p h t.toNNReal d
  change HasDerivAt U v t
  rw [hasDerivAt_iff_tendsto_slope]
  have hevent : ∀ᶠ r in 𝓝[≠] t, 0 < r := eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht)
  have hslope (r : ℝ) (hr : 0 < r) (i : (intrinsicCompact hn p h).SpectralIndex) :
      b.repr (slope U t r) i =
        slope (fun u : ℝ => Real.exp (-(u * (i.1⁻¹ - 1))) * b.repr f i) t r := by
    rw [slope_def_module, map_smul, map_sub, slope_def_field]
    change (r-t)⁻¹ * (b.repr (U r) i - b.repr (U t) i) = _
    simp only [U, intrinsicHeatFlow_repr, b, Real.coe_toNNReal _ hr.le, Real.coe_toNNReal _ ht.le]
    rw [div_eq_inv_mul]
  have hv (i : (intrinsicCompact hn p h).SpectralIndex) :
      b.repr v i = -(Real.exp (-(t*(i.1⁻¹-1))) * ((i.1⁻¹-1) * b.repr f i)) := by
    change b.repr (-intrinsicHeatFlow hn p h t.toNNReal d) i = _
    rw [map_neg]
    change -(b.repr (intrinsicHeatFlow hn p h t.toNNReal d) i) = _
    simp only [intrinsicHeatFlow_repr, b, Real.coe_toNNReal _ ht.le, d, f, intrinsicL_repr]
  refine tendsto_of_dominated_hilbert_coordinates b (𝓝[≠] t) _ v d 2 ?_ ?_
  · intro i
    rw [hv]
    exact (exp_coordinate_hasDerivAt (i.1⁻¹-1) (b.repr f i) t).tendsto_slope.congr'
      (hevent.mono fun r hr => (hslope r hr i).symm)
  · filter_upwards [hevent] with r hr i
    have hD : b.repr d i = (i.1⁻¹-1) * b.repr f i := intrinsicL_repr hn p h q i
    rw [map_sub]
    change |b.repr (slope U t r) i - b.repr v i| ≤ 2 * |b.repr d i|
    rw [hslope r hr i, hv]
    apply (abs_sub _ _).trans
    have hk := intrinsicFrequency_nonneg hn p h i
    have h₁ := exp_coordinate_slope_bound hk ht.le hr.le (a := b.repr f i)
    have h₂ : |-(Real.exp (-(t*(i.1⁻¹-1))) * ((i.1⁻¹-1) * b.repr f i))| ≤ |b.repr d i| := by
      rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), ← hD]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hk)))
    rw [← hD] at h₁
    linarith only [h₁, h₂]

theorem intrinsicGraphEvolution_L_comm (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (q : RoundDomain n) (t : ℝ≥0) :
    weightedH2L p A h.2.1.continuous (intrinsicGraphEvolution hn p h t q) =
      intrinsicHeatFlow hn p h t (weightedH2L p A h.2.1.continuous q) := by
  let b := (intrinsicCompact hn p h).spectralBasis
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicL_repr, value_intrinsicGraphEvolution, intrinsicHeatFlow_repr, intrinsicHeatFlow_repr,
    intrinsicL_repr]
  ring

end YauGap.Moving
