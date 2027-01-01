module

public import Gap.Selection.RotationTensorContract
public import Gap.Selection.RotationTensorDualHeat
public import Gap.Selection.RotationTensorLocalizedPrimitive

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

/-- The nonlocalized primitive estimate has no singularity at zero time.
The generator part is tested against the heat difference, and the mass
part costs only the length divided by the norm scale. -/
theorem tensorHeatPrimitive_dual_to_H1 (hn : 0 < n)
    {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    {L t N : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (hN : 0 ≤ N)
    (hDual : TensorDualBound t F N) :
    tensorRoundH1 t (tensorHeatPrimitive hn L F) ≤ (2+L/t)*N := by
  let X := tensorHeatPrimitive hn L F
  let W l := tensorRotationHeat hn (Real.toNNReal l) X
  let P l := tensorRotationHeat hn (Real.toNNReal l) F
  let D := tensorRoundH1 t X
  have hX : ContDiff ℝ ∞ X := tensorHeatPrimitive_smooth hn hL hF
  have hW (l : ℝ) : ContDiff ℝ ∞ (W l) := tensorRotationHeat_contDiff hn _ hX
  have hD : 0 ≤ D := tensorRoundH1_nonneg _ _
  have hWbound (l : ℝ) (hl : 0 ≤ l) : |roundTensorPair n F (W l)| ≤ N*D :=
    (hDual _ (hW l)).trans (mul_le_mul_of_nonneg_left (tensorRoundH1_heat_contract hn hX ht.le hl) hN)
  have hM : |roundTensorPair n X X| ≤ L*(N*D) := by
    change |roundTensorPair n (fun x => ∫ l in 0..L,P l x) X| ≤ _
    rw [roundTensorPair_time_integral hL (tensorRotationHeat_joint_continuous hn hF.continuous) hX.continuous]
    have he (l : ℝ) : roundTensorPair n (P l) X = roundTensorPair n F (W l) :=
      (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hX.continuous).symm
    simp_rw [he,intervalIntegral.integral_of_le hL]
    have hI := (roundTensorPair_heat_time_continuous hn hF.continuous hX.continuous).intervalIntegrable (μ := volume) 0 L
    calc
      _ ≤ ∫ l in Ioc 0 L, |roundTensorPair n F (W l)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 L)) (fun l => roundTensorPair n F (W l))
      _ ≤ ∫ _ : ℝ in Ioc 0 L, N*D :=
        integral_mono_ae hI.1.abs (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioc).mono fun l hl => hWbound l hl.1.le)
      _ = _ := by
        rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
          Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hL),sub_zero,smul_eq_mul]
  have hK : (∫ x,⟪rotationTensorJet X x,rotationTensorJet X x⟫_ℝ ∂round n) ≤ 2*(N*D) := by
    rw [tensorHeatPrimitive_green hn hL hF hX,
      ← roundTensorPair_heat_selfAdjoint_all hn (Real.toNNReal L) hF.continuous hX.continuous]
    have h₁ := (le_abs_self (roundTensorPair n F X)).trans (hDual X hX)
    have h₂ := (neg_le_abs (roundTensorPair n F (W L))).trans (hWbound L hL)
    change roundTensorPair n F X-roundTensorPair n F (W L) ≤ _
    linarith only [h₁,h₂]
  have he : D^2 = (∫ x,⟪rotationTensorJet X x,rotationTensorJet X x⟫_ℝ ∂round n) +
      t⁻¹*roundTensorPair n X X := by
    unfold D tensorRoundH1 roundTensorPair
    simp only [real_inner_self_eq_norm_sq,hsSq]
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
theorem tensorHeatPrimitive_dual_pair (hn : 0 < n)
    {F G : Amb n → End n} (hG : ContDiff ℝ ∞ G)
    {L t N₁ N₂ : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hDualF : TensorDualBound t F N₁) (hDualG : TensorDualBound t G N₂) :
    |roundTensorPair n F (tensorHeatPrimitive hn L G)| ≤ (2+L/t)*N₁*N₂ := by
  exact (hDualF _ (tensorHeatPrimitive_smooth hn hL hG)).trans
    ((mul_le_mul_of_nonneg_left (tensorHeatPrimitive_dual_to_H1 hn hG hL ht h₂ hDualG) h₁).trans_eq (by ring))

end YauGap.Selection
