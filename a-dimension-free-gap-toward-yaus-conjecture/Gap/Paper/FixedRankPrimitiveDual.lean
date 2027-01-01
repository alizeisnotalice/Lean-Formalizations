module

public import Gap.Paper.FixedRankContract
public import Gap.Paper.FixedRankDualHeat
public import Gap.Paper.FixedRankLocalizedPrimitive
public import Gap.Paper.FixedRankPrimitiveGreen

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

/-- The nonlocalized primitive estimate has no singularity at zero time.
The generator part is tested against the heat difference, and the mass
part costs only the length divided by the norm scale. -/
theorem fixedRankPrimitive_dual_to_H1 (hn : 0 < n)
    {F : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F)
    {L t N : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hN : 0 ≤ N)
    (hDual : FixedRankDualBound t F N) :
    fixedRankRoundH1 t (fixedRankHeatPrimitiveSingle hn L F) ≤ (2+L/t)*N := by
  let X := fixedRankHeatPrimitiveSingle hn L F
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) X
  let P l := fixedRankRotationHeat hn (Real.toNNReal l) F
  let D := fixedRankRoundH1 t X
  have hX : ContDiff ℝ ∞ X := fixedRankHeatPrimitiveSingle_contDiff hn hL hF
  have hW (l : ℝ) : ContDiff ℝ ∞ (W l) := fixedRankRotationHeat_contDiff hn _ hX
  have hD : 0 ≤ D := fixedRankRoundH1_nonneg _ _
  have hWbound (l : ℝ) (hl : 0 ≤ l) : |roundFixedRankPair n F (W l)| ≤ N*D :=
    (hDual _ (hW l)).trans (mul_le_mul_of_nonneg_left (fixedRankRoundH1_heat_contract hn hX ht.le hl) hN)
  have hM : |roundFixedRankPair n X X| ≤ L*(N*D) := by
    change |roundFixedRankPair n (fun x => ∫ l in 0..L,P l x) X| ≤ _
    rw [fixedRankPair_timeIntegral hL (fixedRankRotationHeat_joint_continuous hn hF) hX.continuous]
    have he (l : ℝ) : roundFixedRankPair n (P l) X = roundFixedRankPair n F (W l) :=
      (roundFixedRankPair_heat_selfAdjoint hn _ hF hX).symm
    simp_rw [he,intervalIntegral.integral_of_le hL]
    have hI := (roundFixedRankPair_heat_time_continuous hn hF.continuous hX).intervalIntegrable (μ := volume) 0 L
    calc
      _ ≤ ∫ l in Ioc 0 L, |roundFixedRankPair n F (W l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 L)) (fun l => roundFixedRankPair n F (W l))
      _ ≤ ∫ _ : ℝ in Ioc 0 L, N*D :=
        integral_mono_ae hI.1.abs (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => hWbound l hl.1.le)
      _ = _ := by
        rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
          Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL),sub_zero,smul_eq_mul]
  have hK : (∫ x,⟪fixedRankJet X x,fixedRankJet X x⟫_ℝ ∂round n) ≤ 2*(N*D) := by
    rw [fixedRankHeatPrimitive_green hn hL hF hX,
      ← roundFixedRankPair_heat_selfAdjoint hn (Real.toNNReal L) hF hX]
    have h₁ := (le_abs_self (roundFixedRankPair n F X)).trans (hDual X hX)
    have h₂ := (neg_le_abs (roundFixedRankPair n F (W L))).trans (hWbound L hL)
    change roundFixedRankPair n F X-roundFixedRankPair n F (W L) ≤ _
    linarith only [h₁,h₂]
  have he : D^2 = (∫ x,⟪fixedRankJet X x,fixedRankJet X x⟫_ℝ ∂round n) +
      t⁻¹*roundFixedRankPair n X X := by
    unfold D fixedRankRoundH1 roundFixedRankPair
    simp only [real_inner_self_eq_norm_sq]
    exact Real.sq_sqrt (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg (fun _ => sq_nonneg _))))
  have hB : D^2 ≤ ((2+L/t)*N)*D := by
    rw [he]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hM) (inv_nonneg.mpr ht.le)
    exact (add_le_add hK hh).trans_eq (by simp only [div_eq_mul_inv]; ring)
  change D ≤ (2+L/t)*N
  by_cases hD₀ : D = 0
  · rw [hD₀]
    positivity
  · exact le_of_mul_le_mul_right ((pow_two D).symm.trans_le hB) (lt_of_le_of_ne hD (Ne.symm hD₀))

/-- The unlocalized rank-two primitive, for every length and norm scale. -/
theorem fixedRankPrimitive_dual_pair (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hG : ContDiff ℝ ∞ G)
    {L t N₁ N₂ : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hDualF : FixedRankDualBound t F N₁) (hDualG : FixedRankDualBound t G N₂) :
    |roundFixedRankPair n F (fixedRankHeatPrimitiveSingle hn L G)| ≤ (2+L/t)*N₁*N₂ := by
  exact (hDualF _ (fixedRankHeatPrimitiveSingle_contDiff hn hL hG)).trans
    ((mul_le_mul_of_nonneg_left (fixedRankPrimitive_dual_to_H1 hn hG hL ht h₂ hDualG) h₁).trans_eq (by ring))

end YauGap.Selection
