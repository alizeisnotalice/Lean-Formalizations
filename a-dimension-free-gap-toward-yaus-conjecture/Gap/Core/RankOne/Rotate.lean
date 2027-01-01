module
public import Gap.Core.RankOne.Embedding

/-! # Equivariance of the normalized metric tensor and its adjoint -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def reduce (n : ℕ) : RankThree n →L[ℝ] Amb n :=
  ContinuousLinearMap.adjoint (embed n).toContinuousLinearMap

theorem reduce_pair (v : Amb n) (T : RankThree n) :
    ⟪v,reduce n T⟫_ℝ = ⟪embed n v,T⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem reduce_embed (v : Amb n) : reduce n (embed n v) = v := by
  apply ext_inner_left ℝ
  intro w
  rw [reduce_pair,LinearIsometry.inner_map_map]

theorem reduce_norm (T : RankThree n) : ‖reduce n T‖ ≤ ‖T‖ := by
  have h := abs_real_inner_le_norm (embed n (reduce n T)) T
  rw [← reduce_pair,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),
    LinearIsometry.norm_map] at h
  nlinarith only [h,norm_nonneg (reduce n T),norm_nonneg T]

theorem pullback (g : TensorRotationGroup n) (v : Amb n) :
    rankThreePullback (g : End n) (embed n v) = embed n ((star g : End n) v) := by
  apply rankThree_ext
  intro a b c
  have he : ⟪(star g : End n) v,a⟫_ℝ = ⟪v,(g : End n) a⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [rankThreePair_pullback,embed_pair,embed_pair,he,Unitary.inner_map_map]

theorem reduce_pullback (g : TensorRotationGroup n) (T : RankThree n) :
    reduce n (rankThreePullback (g : End n) T) = (star g : End n) (reduce n T) := by
  apply ext_inner_left ℝ
  intro z
  have h1 : (star g : End n) ((g : End n) z) = z :=
    (Unitary.linearIsometryEquiv g).symm_apply_apply z
  have h2 := rankThreePullback_inner g (embed n ((g : End n) z)) T
  rw [pullback,h1] at h2
  rw [reduce_pair,h2,← reduce_pair]
  exact (ContinuousLinearMap.adjoint_inner_right (g : End n) z (reduce n T)).symm

theorem rotate_embed (g : TensorRotationGroup n) (Y : Amb n → Amb n) (x : Amb n) :
    rotateRankThree g (embed n ∘ Y) x = embed n (rotateVector g Y x) :=
  pullback g _

theorem rotate_reduce (g : TensorRotationGroup n) (W : Amb n → RankThree n) (x : Amb n) :
    rotateVector g (reduce n ∘ W) x = reduce n (rotateRankThree g W x) :=
  (reduce_pullback g _).symm

end YauGap.RankOne
