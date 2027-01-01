module
public import Gap.Core.RankOne.Rotate
public import Gap.Selection.RankThreePrimitiveGreen

/-! # Equality for true rotation heat and its vector-valued primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped Interval

def primitive (hn : 0 < n) (L : ℝ) (Y : Amb n → Amb n) (x : Amb n) :=
  ∫ l in 0..L, vectorRotationHeat hn l.toNNReal Y x

theorem heat_embed (hn : 0 < n) (t : NNReal) (Y : Amb n → Amb n) (x : Amb n) :
    rankThreeRotationHeat hn t (embed n ∘ Y) x = embed n (vectorRotationHeat hn t Y x) := by
  unfold rankThreeRotationHeat vectorRotationHeat
  simp_rw [rotate_embed]
  exact (embed n).integral_comp_comm _

theorem primitive_embed (hn : 0 < n) (L : ℝ) (Y : Amb n → Amb n) :
    rankThreeHeatPrimitiveSingle hn L (embed n ∘ Y) = embed n ∘ primitive hn L Y := by
  funext x
  unfold rankThreeHeatPrimitiveSingle primitive
  simp_rw [heat_embed]
  exact (embed n).intervalIntegral_comp_comm _

theorem primitive_reduce (hn : 0 < n) (L : ℝ) (Y : Amb n → Amb n) :
    primitive hn L Y = reduce n ∘ rankThreeHeatPrimitiveSingle hn L (embed n ∘ Y) := by
  rw [primitive_embed]
  exact funext fun _ => (reduce_embed _).symm

theorem primitive_smooth (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (primitive hn L Y) := by
  rw [primitive_reduce]
  exact (reduce n).contDiff.comp (rankThreeHeatPrimitiveSingle_contDiff hn hL
    ((embed n).toContinuousLinearMap.contDiff.comp hY))

end YauGap.RankOne
