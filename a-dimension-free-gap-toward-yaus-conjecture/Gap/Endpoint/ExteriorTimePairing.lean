module

public import Gap.Endpoint.ExteriorTimeIntegral
public import Gap.Endpoint.SelectedResponseBudgets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Moving Geometry Selection
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}

/-- Pairing the volume gradient of the actual smooth test against a volume
L² class is exactly Hilbert pairing with its smooth gradient class. -/
theorem mixedRoundPair_eq_inner (ha : ContDiff ℝ ∞ a) (q : Form n) :
    mixedRoundPair a q = ⟪classOf (contDiff_gradS ha), q⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((classOf_ae (contDiff_gradS ha)).mono fun x hx =>
    congrArg (fun v : Amb n => ⟪v,q x⟫_ℝ) hx.symm)

/-- Both real pairings in (5.5) act continuously and linearly on the
physical round L² space, with the same weighted probability in the
stress pairing. -/
theorem exists_mixedStressPair_CLM (h : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a) :
    ∃ S : Form n →L[ℝ] ℝ, ∀ q, S q = mixedStressPair (weighted ρ) A a q := by
  let _ := h.2.2.1.1
  obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  let W : Form n ≃L[ℝ] Lp (Amb n) 2 (weighted ρ) :=
    lpMeasureEquiv (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
      ENNReal.ofReal_ne_top p.le_weighted p.weighted_le
  have hW (q : Form n) : W q =ᵐ[weighted ρ] q :=
    lpMeasureEquiv_ae (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p.lower_pos).ne')
      ENNReal.ofReal_ne_top p.le_weighted p.weighted_le q
  let v := classOf (contDiff_gradS ha)
  have hv : W v =ᵐ[weighted ρ] gradS a :=
    (hW v).trans ((withDensity_absolutelyContinuous _ _) (classOf_ae (contDiff_gradS ha)))
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 h.2.1.continuous.continuousOn
  let M := lpFiber A h.2.1.continuous.aestronglyMeasurable C hC
  let S := ((innerSL ℝ) (M (W v))).comp W.toContinuousLinearMap
  refine ⟨S,fun q => ?_⟩
  change ⟪M (W v), W q⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lpFiber_ae A h.2.1.continuous.aestronglyMeasurable C hC (W v),hv,hW q] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]

/-- (5.5) on the finite time truncations of the actual moving one-form.
The right-hand side keeps the graph exterior derivative of the same sum. -/
theorem mixed_timeSum_error_bound (hn : 2 ≤ n) (h : SmoothPair ρ A) {b : Amb n → ℝ}
    {s : ℝ} (hs : 0 < s) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : Charge ρ s a b)
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (I : Finset ι) (q : ι → X → Form n) (d : ι → X → Two n)
    (hq : ∀ i ∈ I, Integrable (q i) μ) (hd : ∀ i ∈ I, Integrable (d i) μ)
    (hE : ∀ i ∈ I, ∀ᵐ t ∂μ, Exterior (q i t) (d i t)) :
    |(∑ i ∈ I, ∫ t, mixedStressPair (weighted ρ) A a (q i t) ∂μ) -
        (s/2)*(∑ i ∈ I, ∫ t, mixedRoundPair a (q i t) ∂μ)| ≤
      10*Real.sqrt (err ρ A a b) *
        bound ρ A s (∑ i ∈ I, ∫ t, q i t ∂μ) (∑ i ∈ I, ∫ t, d i t ∂μ) := by
  obtain ⟨S,hS⟩ := exists_mixedStressPair_CLM h ha
  let V : Form n →L[ℝ] ℝ := innerSL ℝ (classOf (contDiff_gradS ha))
  have hV (q' : Form n) : V q' = mixedRoundPair a q' := (mixedRoundPair_eq_inner ha q').symm
  have hS' :
      mixedStressPair (weighted ρ) A a ((∑ i ∈ I, ∫ t, q i t ∂μ) : Form n) =
        ∑ i ∈ I, ∫ t, mixedStressPair (weighted ρ) A a (q i t) ∂μ := by
    simp only [← hS,map_sum]
    exact Finset.sum_congr rfl fun i hi => (S.integral_comp_comm (hq i hi)).symm
  have hV' : mixedRoundPair a ((∑ i ∈ I, ∫ t, q i t ∂μ) : Form n) =
      ∑ i ∈ I, ∫ t, mixedRoundPair a (q i t) ∂μ := by
    simp only [← hV,map_sum]
    exact Finset.sum_congr rfl fun i hi => (V.integral_comp_comm (hq i hi)).symm
  rw [← hS',← hV']
  apply quantitative_graph hn h hs ha hb hab
  exact exterior_finset_sum I _ _ (fun i hi => exterior_integral μ (hq i hi) (hd i hi) (hE i hi))

/-- The round side of (10.15) vanishes with the scaled volume mass of the
summed marker form. The actual common responses give a uniform bound on
the other factor from Section 4. -/
theorem selected_small_volume_mixed_round (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (q : ∀ i, Form (I i).dim)
    (hV : Tendsto (fun i => r.s i * ‖q i‖^2) atTop (𝓝 0)) :
    Tendsto (fun i => (r.s i/2)*mixedRoundPair (r.a i) (q i)) atTop (𝓝 0) := by
  let v i := classOf (contDiff_gradS (r.smooth i).2.1)
  have hV' : Tendsto (fun i => r.s i * ‖v i‖^2) atTop (𝓝 1) := by
    have hnorm (i : ℕ) : ‖v i‖^2 = ∫ x, ‖gradS (r.a i) x‖^2 ∂round (I i).dim :=
      lp_norm_sq_eq_of_ae _ _ (classOf_ae (contDiff_gradS (r.smooth i).2.1))
    simpa only [hnorm] using selected_central_gradient_tendsto I r
  have hb : Tendsto (fun i => Real.sqrt (r.s i*‖v i‖^2)*Real.sqrt (r.s i*‖q i‖^2)/2)
      atTop (𝓝 0) := by simpa only [Real.sqrt_zero,mul_zero,zero_div] using
        (hV'.sqrt.mul hV.sqrt).div_const 2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hb
  intro i
  have hs := (r.scale_pos i).le
  rw [mixedRoundPair_eq_inner (r.smooth i).2.1,norm_mul,Real.norm_of_nonneg (div_nonneg hs (by norm_num)),
    Real.sqrt_mul hs,Real.sqrt_mul hs,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ (r.s i/2)*(‖v i‖*‖q i‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt (r.s i))^2/2*(‖v i‖*‖q i‖) := by rw [Real.sq_sqrt hs]
        _ = _ := by ring

end YauGap.Endpoint
