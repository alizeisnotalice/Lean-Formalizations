module

public import Gap.Geometry.HalfBound
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace Topology ContDiff
open Moving Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual half-defect pairing on the physical volume Sobolev graph,
with both value factors centered in its one weighted probability space. -/
def graphDefectPair [IsFiniteMeasure (weighted ρ)]
    (p : RoundDensityBounds ρ) (hA : Continuous A) (f g : RoundDomain n) : ℝ :=
  ⟪weightedH2L p A hA f, weightedH2Value p g⟫_ℝ -
    ⟪Geometry.weightedCenteredValue p f, Geometry.weightedCenteredValue p g⟫_ℝ / 2

theorem graphDefectPair_nonneg [IsFiniteMeasure (weighted ρ)]
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (f : RoundDomain n) :
    0 ≤ graphDefectPair p h.2.1.continuous f f := by
  unfold graphDefectPair
  rw [real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (Geometry.weighted_graph_half hn h p f)

/-- Cauchy–Schwarz for the actual half-defect of the common test law, including
zero-defect vectors. -/
theorem graphDefectPair_sq_le [IsFiniteMeasure (weighted ρ)]
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) (f g : RoundDomain n) :
    (graphDefectPair p h.2.1.continuous f g) ^ 2 ≤
      graphDefectPair p h.2.1.continuous f f * graphDefectPair p h.2.1.continuous g g := by
  let D := graphDefectPair p h.2.1.continuous
  have hSym : D g f = D f g := by
    unfold D graphDefectPair
    rw [Geometry.weighted_graph_L_symm hn h p g f,
      real_inner_comm (Geometry.weightedCenteredValue p g)]
  have hpoly (t : ℝ) : 0 ≤ D f f * (t * t) + (2 * D f g) * t + D g g := by
    have heq : D (t • f + g) (t • f + g) =
        D f f * (t * t) + (2 * D f g) * t + D g g := by
      have hE := Geometry.weighted_graph_L_symm hn h p g f
      have hC := real_inner_comm (Geometry.weightedCenteredValue p g)
        (Geometry.weightedCenteredValue p f)
      simp only [D, graphDefectPair, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hE, hC]
      ring
    rw [← heq]
    exact graphDefectPair_nonneg hn p h _
  have hp := discrim_le_zero hpoly
  unfold discrim at hp
  change D f g ^ 2 ≤ D f f * D g g
  nlinarith only [hp]

/-- The centered graph representative is the ambient test with the single
weighted probability mean removed. -/
theorem weighted_graph_centered_smooth_ae [IsFiniteMeasure (weighted ρ)]
    (p : RoundDensityBounds ρ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Geometry.weightedCenteredValue p (smoothRoundH2 (round n) (round_support n) f hf)
      =ᵐ[weighted ρ] fun x => f x - ∫ y, f y ∂weighted ρ := by
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let V := weightedH2Value p
  let μ := weighted ρ
  have hV : V u =ᵐ[μ] f := weightedH2Value_smooth_ae p hf
  have hMean : lpMean μ (V u) = ∫ y, f y ∂μ := lpMean_ae_eq _ _ hV
  change Geometry.weightedCenteredValue p u =ᵐ[μ] _
  rw [Geometry.weightedCenteredValue_apply]
  filter_upwards [hV, Lp.coeFn_sub (V u) (lpMean μ (V u) • lpOne μ),
    Lp.coeFn_smul (lpMean μ (V u)) (lpOne μ), lpOne_ae μ] with x hval hsub hsmul hone
  rw [hsub, Pi.sub_apply, hval, hsmul, Pi.smul_apply, hone, smul_eq_mul, mul_one, hMean]

theorem weighted_graph_centered_smooth_norm_sq [IsFiniteMeasure (weighted ρ)]
    (p : RoundDensityBounds ρ) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ‖Geometry.weightedCenteredValue p (smoothRoundH2 (round n) (round_support n) f hf)‖ ^ 2 =
      variance (weighted ρ) f := by
  rw [lp_norm_sq_eq_of_ae _ _ (weighted_graph_centered_smooth_ae p hf), variance]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The two physical graph pairings agree on smooth tests with the actual
stress Dirichlet integral and its one-law covariance. -/
theorem weighted_graph_pairs_smooth [IsFiniteMeasure (weighted ρ)]
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    let u := smoothRoundH2 (round n) (round_support n) f hf
    let v := smoothRoundH2 (round n) (round_support n) g hg
    (⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p v⟫_ℝ =
        Geometry.mixedEnergy (weighted ρ) A f g) ∧
    (⟪Geometry.weightedCenteredValue p u, Geometry.weightedCenteredValue p v⟫_ℝ =
        Geometry.stressCovariance (weighted ρ) f g) := by
  let u := smoothRoundH2 (round n) (round_support n) f hf
  let v := smoothRoundH2 (round n) (round_support n) g hg
  change (_ = _) ∧ (_ = _)
  constructor
  · rw [L2.inner_def, Geometry.mixedEnergy_eq_integral_Lop hn h hf hg]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous hf,
      weightedH2Value_smooth_ae p hg] with x hL hG
    rw [hL, hG]
    rfl
  · rw [L2.inner_def, Geometry.stressCovariance]
    apply integral_congr_ae
    filter_upwards [weighted_graph_centered_smooth_ae p hf,
      weighted_graph_centered_smooth_ae p hg] with x hF hG
    rw [hF, hG]
    simp [mul_comm]

/-- The defect test in (P:23) has vanishing mixed stress energy once its
physical centered mass tends to zero, its defect budget is bounded, and the
selected response's defect tends to zero. All dimensions and weighted
probability laws may vary with the input. -/
theorem graph_energy_pairing_vanishes
    (dim : ℕ → ℕ) (hDim : ∀ j, 0 < dim j)
    (ρ : ∀ j, Amb (dim j) → ℝ) (A : ∀ j, Amb (dim j) → End (dim j))
    (hp : ∀ j, SmoothPair (ρ j) (A j))
    (p : ∀ j, RoundDensityBounds (ρ j))
    [∀ j, IsFiniteMeasure (weighted (ρ j))]
    (response test : ∀ j, RoundDomain (dim j))
    {M C : ℝ}
    (hRespDefect : Tendsto
      (fun j => graphDefectPair (p j) (hp j).2.1.continuous (response j) (response j))
      atTop (𝓝 0))
    (hTestDefect : ∀ j, graphDefectPair (p j) (hp j).2.1.continuous (test j) (test j) ≤ M)
    (hRespMass : ∀ j, ‖Geometry.weightedCenteredValue (p j) (response j)‖ ≤ C)
    (hTestMass : Tendsto (fun j => ‖Geometry.weightedCenteredValue (p j) (test j)‖)
      atTop (𝓝 0)) :
    Tendsto (fun j =>
      ⟪weightedH2L (p j) (A j) (hp j).2.1.continuous (response j),
        weightedH2Value (p j) (test j)⟫_ℝ) atTop (𝓝 0) := by
  let D j := graphDefectPair (p j) (hp j).2.1.continuous
  let R j := Geometry.weightedCenteredValue (p j) (response j)
  let W j := Geometry.weightedCenteredValue (p j) (test j)
  have hUpper (j : ℕ) :
      |D j (response j) (test j)| ≤ Real.sqrt (D j (response j) (response j) * M) := by
    have hp' := graphDefectPair_sq_le (hDim j) (p j) (hp j) (response j) (test j)
    have hNonneg := graphDefectPair_nonneg (hDim j) (p j) (hp j) (response j)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hp'.trans (mul_le_mul_of_nonneg_left (hTestDefect j) hNonneg))
  have hLimUpper : Tendsto (fun j => Real.sqrt (D j (response j) (response j) * M)) atTop
      (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ (fun j => D j (response j) (response j) * M)) atTop (𝓝 0)
    simpa only [D, zero_mul, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hRespDefect.mul_const M))
  have hLimD : Tendsto (fun j => D j (response j) (test j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hLimUpper.eventually_lt_const hε] with j hj
    rw [Real.dist_eq, sub_zero]
    exact (hUpper j).trans_lt hj
  have hLimMass : Tendsto (fun j => ⟪R j, W j⟫_ℝ) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => C * ‖W j‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hTestMass.const_mul C
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hh.eventually_lt_const hε] with j hj
    rw [Real.dist_eq, sub_zero]
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hRespMass j) (norm_nonneg _))).trans_lt hj
  have heq (j : ℕ) : ⟪weightedH2L (p j) (A j) (hp j).2.1.continuous (response j),
      weightedH2Value (p j) (test j)⟫_ℝ =
        D j (response j) (test j) + ⟪R j, W j⟫_ℝ / 2 := by
    unfold D graphDefectPair R W
    ring
  simp_rw [heq]
  simpa only [zero_div, add_zero] using hLimD.add (hLimMass.div_const 2)

/-- The smooth-common-test version of the defect transfer used immediately
before (P:24). The response's half-defect and the test's mass vanish in a
single shared weighted law at each input. The test may depend on the input
in both its dimension and its spatial shape. -/
theorem mixed_energy_vanishes_for_small_test_mass
    (dim : ℕ → ℕ) (hDim : ∀ j, 0 < dim j)
    (ρ : ∀ j, Amb (dim j) → ℝ) (A : ∀ j, Amb (dim j) → End (dim j))
    (hp : ∀ j, SmoothPair (ρ j) (A j))
    (response test : ∀ j, Amb (dim j) → ℝ)
    (hRespSmooth : ∀ j, ContDiff ℝ ∞ (response j))
    (hTestSmooth : ∀ j, ContDiff ℝ ∞ (test j))
    {M C : ℝ} (hC : 0 ≤ C)
    (hRespDefect : Tendsto
      (fun j => energy (weighted (ρ j)) (A j) (response j) -
        variance (weighted (ρ j)) (response j) / 2) atTop (𝓝 0))
    (hTestEnergy : ∀ j, energy (weighted (ρ j)) (A j) (test j) ≤ M)
    (hRespMass : ∀ j, massSq (weighted (ρ j)) (response j) ≤ C ^ 2)
    (hTestMass : Tendsto (fun j => massSq (weighted (ρ j)) (test j)) atTop (𝓝 0)) :
    Tendsto (fun j => Geometry.mixedEnergy (weighted (ρ j)) (A j) (response j) (test j))
      atTop (𝓝 0) := by
  let hProb (j : ℕ) : IsProbabilityMeasure (weighted (ρ j)) := (hp j).2.2.1.1
  let hFinite (j : ℕ) : IsFiniteMeasure (weighted (ρ j)) := inferInstance
  have hExists (j : ℕ) : Nonempty (RoundDensityBounds (ρ j)) :=
    exists_roundDensityBounds (hp j).1.continuous (fun x hx => ((hp j).2.2.2 x hx).1)
  let p j := Classical.choice (hExists j)
  let U j := smoothRoundH2 (round (dim j)) (round_support (dim j)) (response j) (hRespSmooth j)
  let W j := smoothRoundH2 (round (dim j)) (round_support (dim j)) (test j) (hTestSmooth j)
  have hdiag (j : ℕ) (f : Amb (dim j) → ℝ) (hf : ContDiff ℝ ∞ f) :
      let Z := smoothRoundH2 (round (dim j)) (round_support (dim j)) f hf
      graphDefectPair (p j) (hp j).2.1.continuous Z Z =
        energy (weighted (ρ j)) (A j) f - variance (weighted (ρ j)) f / 2 := by
    let Z := smoothRoundH2 (round (dim j)) (round_support (dim j)) f hf
    change graphDefectPair (p j) (hp j).2.1.continuous Z Z = _
    unfold graphDefectPair
    rw [(weighted_graph_pairs_smooth (hDim j) (p j) (hp j) hf hf).1,
      real_inner_self_eq_norm_sq, weighted_graph_centered_smooth_norm_sq (p j) hf]
    rfl
  have hDU : Tendsto (fun j => graphDefectPair (p j) (hp j).2.1.continuous (U j) (U j))
      atTop (𝓝 0) := by
    simpa only [U, hdiag] using hRespDefect
  have hDW (j : ℕ) : graphDefectPair (p j) (hp j).2.1.continuous (W j) (W j) ≤ M := by
    change graphDefectPair (p j) (hp j).2.1.continuous
      (smoothRoundH2 (round (dim j)) (round_support (dim j)) (test j) (hTestSmooth j))
      (smoothRoundH2 (round (dim j)) (round_support (dim j)) (test j) (hTestSmooth j)) ≤ M
    rw [hdiag]
    have hvar := variance_nonneg (weighted (ρ j)) (test j)
    linarith only [hTestEnergy j, hvar]
  have hCU (j : ℕ) : ‖Geometry.weightedCenteredValue (p j) (U j)‖ ≤ C := by
    have hh : ‖Geometry.weightedCenteredValue (p j) (U j)‖ ^ 2 ≤ C ^ 2 := by
      rw [show ‖Geometry.weightedCenteredValue (p j) (U j)‖ ^ 2 =
        variance (weighted (ρ j)) (response j) from
          weighted_graph_centered_smooth_norm_sq (p j) (hRespSmooth j)]
      exact ((hp j).2.2.1.variance_le (hRespSmooth j).continuous).trans (hRespMass j)
    exact le_of_pow_le_pow_left₀ (by norm_num) hC hh
  have hCW : Tendsto (fun j => ‖Geometry.weightedCenteredValue (p j) (W j)‖) atTop (𝓝 0) := by
    have hLimit : Tendsto (fun j => Real.sqrt (massSq (weighted (ρ j)) (test j))) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ (fun j => massSq (weighted (ρ j)) (test j))) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hTestMass)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hLimit
    rw [← Real.sqrt_sq (norm_nonneg (Geometry.weightedCenteredValue (p j) (W j)))]
    apply Real.sqrt_le_sqrt
    rw [show ‖Geometry.weightedCenteredValue (p j) (W j)‖ ^ 2 =
      variance (weighted (ρ j)) (test j) from
        weighted_graph_centered_smooth_norm_sq (p j) (hTestSmooth j)]
    exact (hp j).2.2.1.variance_le (hTestSmooth j).continuous
  have he := graph_energy_pairing_vanishes dim hDim ρ A hp p U W hDU hDW hCU hCW
  exact he.congr' (Eventually.of_forall fun j =>
    (weighted_graph_pairs_smooth (hDim j) (p j) (hp j) (hRespSmooth j) (hTestSmooth j)).1)

end YauGap.Endpoint
