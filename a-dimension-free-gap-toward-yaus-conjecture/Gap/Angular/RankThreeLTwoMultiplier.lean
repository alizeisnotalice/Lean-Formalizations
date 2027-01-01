module

public import Gap.Selection.RankThreeSobolevMultiplier
public import Gap.Angular.RankThreeBandTrace

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

/-- A scalar cutoff is bounded on actual rank-three Sobolev tests by its
supremum and the integrated multiplication cost of its gradient. -/
theorem rankThreeSmoothMul_jet_square (hn : 0 < n) {t : ℝ} (_ht : 0 < t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) (F : SmoothRankThreeFields n) :
    ‖rankThreeSobolevJet n t (rankThreeSmoothMul hχ F)‖^2 ≤
      2*‖rankThreeSobolevJet n t F‖^2+
        2*(∫ x,‖F.val x‖^2*‖gradS χ x‖^2 ∂round n) := by
  let μ := round n
  let U := rankThreeSmoothMul hχ F
  let v x := ‖F.val x‖^2*‖gradS χ x‖^2
  change ‖rankThreeScaledFullJetLp t U‖^2 ≤ 2*‖rankThreeScaledFullJetLp t F‖^2+2*(∫ x,v x ∂μ)
  have hv : Integrable v μ := round_integrable_of_continuous (((smoothRankThree F).continuous.norm.pow 2).mul
    ((contDiff_gradS hχ).continuous.norm.pow 2))
  have hJ := (Lp.memLp (rankThreeScaledFullJetLp t F)).integrable_norm_pow (by norm_num)
  rw [hilbert_Lp_normSq,hilbert_Lp_normSq,← integral_const_mul,← integral_const_mul,
    ← integral_add (hJ.const_mul 2) (hv.const_mul 2)]
  apply integral_mono_ae ((Lp.memLp (rankThreeScaledFullJetLp t U)).integrable_norm_pow (by norm_num))
    ((hJ.const_mul 2).add (hv.const_mul 2))
  filter_upwards [round_support n,rankThreeScaledFullJetLp_ae t U,rankThreeScaledFullJetLp_ae t F] with x hx hU hF
  change ‖(rankThreeScaledFullJetLp t U : Lp _ 2 μ) x‖^2 ≤
    2*‖(rankThreeScaledFullJetLp t F : Lp _ 2 μ) x‖^2+2*v x
  rw [hU,hF]
  change ‖rankThreeScaledFullJet t (fun y ↦ χ y • F.val y) x‖^2 ≤ 2*‖rankThreeScaledFullJet t F.val x‖^2+2*v x
  rw [rankThreeScaledJet_scalar_mul hχ (smoothRankThree F)]
  let X := χ x • rankThreeScaledFullJet t F.val x
  let Y := WithLp.toLp 2 ((0 : RankThree n),rankThreeWeightJet χ (F.val x) x)
  have hX : ‖X‖^2 ≤ ‖rankThreeScaledFullJet t F.val x‖^2 := by
    unfold X
    rw [norm_smul,Real.norm_eq_abs,mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hχ₀ x hx) 2
  have hY : ‖Y‖^2 = v x := by
    unfold Y
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:RankThree n)‖^2+‖rankThreeWeightJet χ (F.val x) x‖^2)^2 = v x
    rw [norm_zero,zero_pow two_ne_zero,zero_add,Real.sq_sqrt (sq_nonneg _),
      rankThreeWeightJet_norm hn χ (F.val x) hx]
    unfold v
    ring
  have hTriangle : ‖X+Y‖^2 ≤ 2*‖X‖^2+2*‖Y‖^2 := by
    have h := sq_nonneg ‖X-Y‖
    rw [norm_sub_sq_real] at h
    rw [norm_add_sq_real]
    linarith only [h]
  exact hTriangle.trans (add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
    (mul_le_mul_of_nonneg_left hY.le (by norm_num)))

set_option maxHeartbeats 650000 in
/-- A uniform gradient approximation of a physical scalar volume multiplier
preserves a dimension-free rank-three jet bound for its smooth tests. -/
theorem rankThreeSmoothMul_of_gradient_approx (hn : 0 < n) {t M : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    {d : Amb n → Amb n} (hd : MemLp d 2 (round n))
    (hErr : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x-d x‖ ≤ 1)
    (F : SmoothRankThreeFields n) (hFT : TangentRankThree F.val)
    (hCost : (∫ x,‖F.val x‖^2*‖d x‖^2 ∂round n) ≤ M*‖rankThreeSobolevJet n t F‖^2) :
    ‖rankThreeSobolevJet n t (rankThreeSmoothMul hχ F)‖^2 ≤
      (6+4*M)*‖rankThreeSobolevJet n t F‖^2 := by
  let μ := round n
  let L := ‖rankThreeSobolevJet n t F‖^2
  let A x := ‖F.val x‖^2
  have hAi : Integrable A μ := round_integrable_of_continuous ((smoothRankThree F).continuous.norm.pow 2)
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) ((smoothRankThree F).continuous.norm.pow 2).continuousOn
  have hDi : Integrable (fun x ↦ A x*‖d x‖^2) μ :=
    (hd.integrable_norm_pow (by norm_num)).bdd_mul ((smoothRankThree F).continuous.norm.pow 2).aestronglyMeasurable hB
  have hMass := rankThree_local_mass_le_jet hn ht ht₁ F hFT (Set.univ : Set (Amb n))
  rw [Measure.restrict_univ] at hMass
  have hM : (∫ x,A x ∂μ) ≤ L := hMass.trans (mul_le_of_le_one_left (sq_nonneg _) ht₁)
  have hG : (∫ x,A x*‖gradS χ x‖^2 ∂μ) ≤
      2*(∫ x,A x*‖d x‖^2 ∂μ)+2*(∫ x,A x ∂μ) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hDi.const_mul 2) (hAi.const_mul 2)]
    apply integral_mono_ae (round_integrable_of_continuous (((smoothRankThree F).continuous.norm.pow 2).mul
      ((contDiff_gradS hχ).continuous.norm.pow 2))) ((hDi.const_mul 2).add (hAi.const_mul 2))
    filter_upwards [round_support n] with x hx
    have hu : ‖gradS χ x‖ ≤ ‖gradS χ x-d x‖+‖d x‖ := norm_le_norm_sub_add (gradS χ x) (d x)
    have he : ‖gradS χ x-d x‖+‖d x‖ ≤ 1+‖d x‖ := add_le_add_left (hErr x hx) ‖d x‖
    have h₁ : ‖gradS χ x‖ ≤ ‖d x‖+1 := hu.trans (he.trans_eq (add_comm (1:ℝ) ‖d x‖))
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have h₃ : ‖gradS χ x‖^2 ≤ 2*‖d x‖^2+2 := by nlinarith only [h₂,sq_nonneg (‖d x‖-1)]
    exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖F.val x‖)).trans_eq (by simp only [Pi.add_apply]; ring)
  have hQ := rankThreeSmoothMul_jet_square hn ht hχ hχ₀ F
  change _ ≤ 2*L+2*(∫ x,A x*‖gradS χ x‖^2 ∂μ) at hQ
  change _ ≤ M*L at hCost
  change _ ≤ (6+4*M)*L
  linarith only [hQ,hG,hCost,hM]

end YauGap.Geometry
