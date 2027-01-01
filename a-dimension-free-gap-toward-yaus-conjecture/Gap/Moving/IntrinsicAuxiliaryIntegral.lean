module

public import Gap.Moving.IntrinsicAuxiliary

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped InnerProductSpace NNReal Topology Interval

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem integrable_intrinsicAuxiliary_heat (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (θ a : ℝ) (f : Lp ℝ 2 (weighted ρ)) :
    IntegrableOn (fun w : ℝ => Real.exp (-w) • intrinsicHeatFlow hn p h (a+θ*w).toNNReal f) (Ioi 0) := by
  let F := fun w : ℝ => intrinsicHeatFlow hn p h (a+θ*w).toNNReal f
  have hF : Continuous F :=
    ((intrinsicHeatFlow_continuous_time hn p h f).comp continuous_real_toNNReal).comp (by fun_prop)
  refine ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).smul hF).aestronglyMeasurable
  · apply Eventually.of_forall
    intro w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (intrinsicHeatFlow_contracts hn p h _ f) (Real.exp_pos _).le

/-- The graph resolvent construction equals the paper's exponentially
weighted average of intrinsic heats, with its precise time shift. -/
theorem intrinsicAuxiliaryGraph_integral (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {θ : ℝ} (hθ : 0 < θ) (f : Lp ℝ 2 (weighted ρ)) {l : ℝ}
    (hl : 0 ≤ θ-2*l) :
    weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) =
      ∫ w in Ioi 0, Real.exp (-w) • intrinsicHeatFlow hn p h (θ - 2*l + θ*w).toNNReal f := by
  let T := intrinsicCompact hn p h
  let b := T.spectralBasis
  let a := θ-2*l
  let F := fun w : ℝ => Real.exp (-w) • intrinsicHeatFlow hn p h (a+θ*w).toNNReal f
  change weightedH2Value p (intrinsicAuxiliaryGraph hn p h hθ f l) = ∫ w in Ioi 0, F w
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [intrinsicAuxiliaryGraph_value, intrinsicHeatFlow_repr, intrinsicEulerStep_repr,
    Real.coe_toNNReal _ hl]
  let k := i.1⁻¹ - 1
  have hk : 0 ≤ k := intrinsicFrequency_nonneg hn p h i
  let E := innerSL ℝ (b i)
  have hE (v : Lp ℝ 2 (weighted ρ)) : b.repr v i = E v := b.repr_apply_apply v i
  change Real.exp (-(a*k)) * ((1+θ*k)⁻¹ * b.repr f i) = b.repr (∫ w in Ioi 0, F w) i
  have hFi : Integrable F (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_intrinsicAuxiliary_heat hn p h θ a f
  rw [hE (∫ w in Ioi 0, F w), ← E.integral_comp_comm hFi]
  have hfun : (fun w => E (F w)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun w => (Real.exp (-(a*k)) * b.repr f i) * Real.exp (-(1+θ*k)*w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have htime : 0 ≤ a+θ*w := add_nonneg hl (mul_nonneg hθ.le hw.le)
    change E (Real.exp (-w) • intrinsicHeatFlow hn p h (a+θ*w).toNNReal f) = _
    rw [← hE, map_smul]
    change Real.exp (-w) * b.repr (intrinsicHeatFlow hn p h (a+θ*w).toNNReal f) i = _
    rw [intrinsicHeatFlow_repr, Real.coe_toNNReal _ htime]
    change Real.exp (-w) * (Real.exp (-((a+θ*w)*k)) * b.repr f i) = _
    rw [← mul_assoc, ← Real.exp_add, mul_right_comm (Real.exp (-(a*k))) (b.repr f i),
      ← Real.exp_add]
    congr 2
    ring
  have hneg : -(1+θ*k) < 0 := neg_lt_zero.mpr (zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hθ.le hk)))
  rw [integral_congr_ae hfun, integral_const_mul, integral_exp_mul_Ioi hneg,
    mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]
  ring

end YauGap.Moving
