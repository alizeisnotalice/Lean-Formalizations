module
public import Gap.Core.RankOne.Rotate

/-! # Differentiating the equivariance and comparing Lie jets -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem lie_embed (a b x : Amb n) {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    rankThreeLieDerivative (planeKilling a b) (embed n ∘ Y) x =
      embed n (vectorLieDerivative (planeKilling a b) Y x) := by
  have hG : ContDiff ℝ ∞ (embed n ∘ Y) := (embed n).toContinuousLinearMap.contDiff.comp hY
  have h1 := coordinateRotation_rankThree_derivative_zero a b x hG
  have h2 := (embed n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (coordinateRotation_vector_derivative_zero a b x hY)
  simp_rw [rotate_embed] at h1
  exact h1.unique h2

theorem lie_reduce (a b x : Amb n) {W : Amb n → RankThree n} (hW : ContDiff ℝ ∞ W) :
    vectorLieDerivative (planeKilling a b) (reduce n ∘ W) x =
      reduce n (rankThreeLieDerivative (planeKilling a b) W x) := by
  have h1 := coordinateRotation_vector_derivative_zero a b x ((reduce n).contDiff.comp hW)
  have h2 := (reduce n).hasFDerivAt.comp_hasDerivAt 0
    (coordinateRotation_rankThree_derivative_zero a b x hW)
  simp_rw [rotate_reduce] at h1
  exact h1.unique h2

abbrev JetSpace (n : ℕ) := PiLp 2 (fun _ : RotationPlanes n => Amb n)

def jet (Y : Amb n → Amb n) (x : Amb n) : JetSpace n :=
  WithLp.toLp 2 (fun p : RotationPlanes n =>
    Real.sqrt (1/(2*(n:ℝ))) • vectorLieDerivative (coordinateKilling p) Y x)

theorem jet_embed {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) (i : RotationPlanes n) :
    rankThreeJet (embed n ∘ Y) x i = embed n (jet Y x i) := by
  change Real.sqrt (1/(2*(n:ℝ))) • rankThreeLieDerivative (coordinateKilling i) (embed n ∘ Y) x =
    embed n (Real.sqrt (1/(2*(n:ℝ))) • vectorLieDerivative (coordinateKilling i) Y x)
  rw [map_smul,coordinateKilling,lie_embed _ _ _ hY]

theorem jet_reduce {W : Amb n → RankThree n} (hW : ContDiff ℝ ∞ W) (x : Amb n) (i : RotationPlanes n) :
    jet (reduce n ∘ W) x i = reduce n (rankThreeJet W x i) := by
  change Real.sqrt (1/(2*(n:ℝ))) • vectorLieDerivative (coordinateKilling i) (reduce n ∘ W) x =
    reduce n (Real.sqrt (1/(2*(n:ℝ))) • rankThreeLieDerivative (coordinateKilling i) W x)
  rw [map_smul,coordinateKilling,lie_reduce _ _ _ hW]

theorem jet_embed_sq {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    ‖rankThreeJet (embed n ∘ Y) x‖^2 = ‖jet Y x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [jet_embed hY,LinearIsometry.norm_map]

theorem jet_reduce_sq {W : Amb n → RankThree n} (hW : ContDiff ℝ ∞ W) (x : Amb n) :
    ‖jet (reduce n ∘ W) x‖^2 ≤ ‖rankThreeJet W x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [jet_reduce hW]
  exact pow_le_pow_left₀ (norm_nonneg _) (reduce_norm _) _

end YauGap.RankOne
