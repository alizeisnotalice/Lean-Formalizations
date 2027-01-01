module

public import Gap.Geometry.TensorJetRescale
public import Gap.Selection.RankOneNativeRescale

/-! # Unit-scale weak jet energy is controlled by the shorter physical scale -/

@[expose] public noncomputable section

open MeasureTheory YauGap.Selection YauGap.RankOne InnerProductSpace
open scoped Topology ENNReal
namespace YauGap.Geometry

theorem scaleFirstSquare_norm_le {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {μ : Measure X} {a : ℝ} (ha : |a| ≤ 1) (V : Lp (WithLp 2 (A × B)) 2 μ) :
    ‖scaleFirstSquare a V‖ ≤ ‖V‖ := by
  let L := scaleFirstComponent (H := A) (E := B) a
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (fun v =>
    (scaleFirstComponent_norm_le ha v).trans_eq (one_mul _).symm)
  exact (L.norm_compLp_le V).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

theorem tensorRescale_norm_le {n : ℕ} {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1)
    (V : tensorSobolevSpace n l) : ‖tensorRescale n hl V‖ ≤ ‖V‖ := by
  change ‖scaleFirstSquare (Real.sqrt l) V.val‖ ≤ ‖V.val‖
  exact scaleFirstSquare_norm_le
    ((abs_of_nonneg (Real.sqrt_nonneg _)).trans_le ((Real.sqrt_le_sqrt hl₁).trans_eq Real.sqrt_one)) V.val

theorem rankThreeRescale_norm_le {n : ℕ} {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1)
    (V : rankThreeSobolevSpace n l) : ‖rankThreeRescale n hl V‖ ≤ ‖V‖ := by
  change ‖scaleFirstSquare (Real.sqrt l) V.val‖ ≤ ‖V.val‖
  exact scaleFirstSquare_norm_le
    ((abs_of_nonneg (Real.sqrt_nonneg _)).trans_le ((Real.sqrt_le_sqrt hl₁).trans_eq Real.sqrt_one)) V.val

theorem rankOneNativeJet_rescale_norm_le {n : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1)
    (V : rankThreeSobolevSpace n l) :
    ‖RankOne.rankOneNativeJet hn zero_lt_one (rankThreeRescale n hl V)‖ ≤
      ‖RankOne.rankOneNativeJet hn hl V‖ := by
  rw [RankOne.rankOneNativeJet_rescale]
  exact scaleFirstSquare_norm_le
    ((abs_of_nonneg (Real.sqrt_nonneg _)).trans_le ((Real.sqrt_le_sqrt hl₁).trans_eq Real.sqrt_one)) _

end YauGap.Geometry
