module

public import Gap.Selection.RoundGraphPoincare
public import Gap.Moving.WeightedGraphIdentities

/-! # Weighted Hilbert graph identities used by the half-endpoint proof -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weighted_graph_L_symm (hn : 0 < n) (h : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    (u v : RoundDomain n) :
    ⟪weightedH2L p A h.2.1.continuous u, weightedH2Value p v⟫_ℝ =
      ⟪weightedH2L p A h.2.1.continuous v, weightedH2Value p u⟫_ℝ := by
  let τ := weighted ρ
  let L := weightedH2L p A h.2.1.continuous
  let V := weightedH2Value p
  let K : Set (RoundDomain n × RoundDomain n) :=
    {z | ⟪L z.1, V z.2⟫_ℝ = ⟪L z.2, V z.1⟫_ℝ}
  have hClosed : IsClosed K := isClosed_eq
    ((L.continuous.comp continuous_fst).inner (V.continuous.comp continuous_snd))
    ((L.continuous.comp continuous_snd).inner (V.continuous.comp continuous_fst))
  let lift := fun f : Limit.SmoothSphereTests n => smoothRoundH2 (round n) (round_support n) f.val f.property
  have hDense : DenseRange lift := smoothRoundH2_denseRange (round_support n)
  change (u,v) ∈ K
  apply (closure_minimal ?_ hClosed) ((hDense.prodMap hDense) (u,v))
  rintro _ ⟨⟨f,g⟩,rfl⟩
  have he (F G : Limit.SmoothSphereTests n) :
      ⟪L (lift F), V (lift G)⟫_ℝ = mixedEnergy τ A F.val G.val := by
    rw [mixedEnergy_eq_integral_Lop hn h F.property G.property, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedH2L_smooth_ae p h.2.1.continuous F.property,
      weightedH2Value_smooth_ae p G.property] with x hx hy
    change ⟪L (lift F) x, V (lift G) x⟫_ℝ = _
    rw [hx, hy]
    change G.val x * Lop A F.val x = _
    rfl
  change ⟪L (lift f), V (lift g)⟫_ℝ = ⟪L (lift g), V (lift f)⟫_ℝ
  rw [he, he]
  apply integral_congr_ae
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  exact (hx.2.1 _ _).trans (real_inner_comm _ _)

private theorem volumeToWeighted_lpOne [IsFiniteMeasure (weighted ρ)] (p : RoundDensityBounds ρ) :
    p.volumeToWeighted (lpOne (round n)) = lpOne (weighted ρ) := by
  apply Lp.ext
  have h : lpOne (round n) =ᵐ[weighted ρ] fun _ => (1 : ℝ) :=
    (Measure.absolutelyContinuous_of_le_smul p.weighted_le) (lpOne_ae (round n))
  exact (p.volumeToWeighted_ae (lpOne (round n))).trans (h.trans (lpOne_ae (weighted ρ)).symm)

theorem weighted_graph_poincare (hn : 0 < n) (h : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsFiniteMeasure (weighted ρ)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RoundDomain n, lpMean (weighted ρ) (weightedH2Value p u) = 0 →
      ‖weightedH2Value p u‖ ^ 2 ≤ C * ‖roundH2Gradient u‖ ^ 2 := by
  obtain ⟨C, hC, hP⟩ := round_graph_poincare hn
  let M := p.volumeToWeighted.toContinuousLinearMap
  refine ⟨(‖M‖ ^ 2 + 1) * C, by positivity, ?_⟩
  intro u hu
  let V := weightedH2Value p u
  let W := roundH2Value u
  let c := lpMean (round n) W
  have hm : ⟪lpOne (weighted ρ), V⟫_ℝ = 0 := hu
  have h0 : ‖V‖ ^ 2 ≤ ‖V - c • lpOne (weighted ρ)‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (lpOne (weighted ρ)) V,
      hm, mul_zero, mul_zero, sub_zero]
    linarith [sq_nonneg ‖c • lpOne (weighted ρ)‖]
  have he : V - c • lpOne (weighted ρ) = M (W - c • lpOne (round n)) := by
    simp only [map_sub, map_smul, M, ContinuousLinearEquiv.coe_coe, volumeToWeighted_lpOne]
    rfl
  have hnorm := pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm (W - c • lpOne (round n))) 2
  rw [mul_pow] at hnorm
  rw [he] at h0
  have ht := mul_le_mul_of_nonneg_left (hP u) (sq_nonneg ‖M‖)
  change ‖M‖ ^ 2 * ‖W - c • lpOne (round n)‖ ^ 2 ≤ _ at ht
  exact h0.trans (hnorm.trans (ht.trans (by
    nlinarith only [mul_nonneg hC.le (sq_nonneg ‖roundH2Gradient u‖)])))

theorem weighted_graph_X_mean_zero (hn : 0 < n) (h : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) (s : ℝ) [IsFiniteMeasure (weighted ρ)] (u : RoundDomain n) :
    lpMean (weighted ρ) (weightedH2X p h.1.continuous s u) = 0 := by
  let K : Set (RoundDomain n) :=
    {v | lpMean (weighted ρ) (weightedH2X p h.1.continuous s v) = 0}
  have hclosed : IsClosed K := isClosed_eq ((lpMean (weighted ρ)).continuous.comp
    (weightedH2X p h.1.continuous s).continuous) continuous_const
  change u ∈ K
  apply closure_minimal _ hclosed (smoothRoundH2_denseRange (round_support n) u)
  rintro u' ⟨f, rfl⟩
  have hf := Limit.SmoothSphereTests.smooth f
  change lpMean (weighted ρ) (weightedH2X p h.1.continuous s
    (smoothRoundH2 (round n) (round_support n) f.val hf)) = 0
  rw [lpMean_ae_eq _ _ (weightedH2X_smooth_ae p h.1.continuous s hf),
    weighted_integral_eq_mul h]
  have he : (fun x => ρ x * Xop s ρ f.val x) =ᵐ[round n]
      fun x => -s * lapS f.val x := by
    filter_upwards [round_support n] with x hx
    have hne := (h.2.2.2 x hx).1.ne'
    rw [Xop, mul_comm (ρ x), div_mul_cancel₀ _ hne, neg_mul]
  rw [integral_congr_ae he, integral_const_mul, integral_round_lapS_zero hn hf, mul_zero]

end YauGap.Geometry
